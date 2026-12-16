import TimeTravelZF.RoofTicks
import TimeTravelZF.SmallerRow

/-! Inverting membership at a bank or row. A sealed insert cannot
simulate either label, even if a trip identified point names. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game

variable {N a j i t v : Nat} {L K : Ledger} {s : State} {moves : List Move}
  {f : Nat → Nat} {b : Batch N} {check : EntryTest} {C : ZF.Formula}
  {coords : List Nat} {ρ : Nat → Nat} {e : Evidence} {l : Label} {x y : Ref}

theorem Payload.liveTag {p : b.Seal s f a j i t}
    (data : Payload p K C coords ρ) (inc : Extends K L)
    (ok : run N (seed N) moves = some s) :
    Tagged L s (f j) (.insert C coords) := by
  let d := p.pair.travel
  have page : d.past = b.frozen.now := p.pair.page
  have mark : d.mark.hist[j]? = some (f j) := by
    rw [show d.mark.hist = (List.range (b.first+1)).map f from p.pair.mark,
      List.getElem?_map,List.getElem?_range p.index]
    rfl
  have img := (recorded_run ok).now.image (List.mem_of_getElem? d.markAt) d.page
  obtain ⟨old,new,ho,hn,tick⟩ := img.coord mark
  rw [page] at ho
  obtain ⟨z,hz,roof,tag⟩ := data.tag
  cases Option.some.inj (ho.symm.trans hz)
  obtain ⟨_,_,now,saved⟩ := coherent_run ok
  have hn' := now new (List.mem_of_getElem? hn)
  have pageAt : s.archive[d.mark.tick]? = some b.frozen.now :=
    d.page.trans (congrArg some page)
  have ho' := saved _ (List.mem_of_getElem? pageAt) old (List.mem_of_getElem? ho)
  rw [tick] at hn'
  exact ⟨new,hn,(Option.some.inj (hn'.symm.trans ho')).trans roof,by rw [tick]; exact inc tag⟩

def AdmitsRow (k : Nat) : Label → Prop
  | .bank => True
  | .row n => k < n
  | .insert .. => False

def RowTarget : Label → Prop
  | .bank | .row _ => True
  | .insert .. => False

theorem Valid.memberRow (h : Valid N check L s (.mem x y) e)
    (ok : run N (seed N) moves = some s)
    (tag : Tagged L s v l) (target : RowTarget l) (eq : y = pt s v) :
    ∃ j i xs, e = .slots (j :: i :: xs) ∧ x = pt s i ∧
      Chain L s xs.length i xs ∧ AdmitsRow xs.length l := by
  cases h with
  | @member _ _ i j xs _ _ _ cert =>
    cases cert with
    | roof r => exact (tag.notRoof r ok eq.symm).elim
    | @row n k trail label row lt =>
      have hl := tag.agrees label ok eq.symm
      subst l
      exact ⟨j,i,trail,rfl,rfl,by rw [row.length]; exact row,by rw [row.length]; exact lt⟩
    | @bank k trail label row =>
      have hl := tag.agrees label ok eq.symm
      subst l
      exact ⟨j,i,trail,rfl,rfl,by rw [row.length]; exact row,True.intro⟩
  | sealedMem p inc data _ =>
    have same : pt s _ = pt s _ := congrArg Ref.point (point_eq (saturated_run ok) p.location)
    have hl := tag.agrees (data.liveTag inc ok) ok (same.trans eq).symm
    rw [hl] at target
    exact False.elim target

theorem Valid.bankData (h : Valid N check L s (.bank y) e) :
    ∃ v, y = pt s v ∧ Tagged L s v .bank := by
  cases h with
  | bank b => exact ⟨_,rfl,b.tag⟩

def rowRead (strict : Bool) : Evidence → Option Evidence
  | .slots (_ :: i :: xs) =>
    let chain := Evidence.slots (i :: xs)
    some (.number xs.length (if strict then .pair .atom chain else chain))
  | _ => none

theorem bankRead {d : Evidence} {w : Frame}
    (ok : run N (seed N) moves = some s)
    (bank : Valid N check L s (.bank y) d)
    (member : Valid N check L s (.mem (atRef s w i) y) e) :
    ∃ value, rowRead false e = some value ∧
      Valid N check L s (onBoard s.now w.rep w.nums (.exN (.row (.var 0) i))) value := by
  obtain ⟨v,eq,tag⟩ := bank.bankData
  obtain ⟨j,k,trail,rfl,atK,row,_⟩ := member.memberRow ok tag True.intro eq
  refine ⟨_,rfl,number_iff.mpr ⟨trail.length,.slots (k :: trail),rfl,?_⟩⟩
  change Valid N check L s (.row (.val trail.length) (atRef s w i)) _
  rw [atK]
  exact .row row

theorem lowerRead {d : Evidence} {w : Frame} {q : Num}
    (ok : run N (seed N) moves = some s)
    (head : Valid N check L s (.row (.val (q.eval w.nums)) y) d)
    (member : Valid N check L s (.mem (atRef s w i) y) e) :
    ∃ value, rowRead true e = some value ∧
      Valid N check L s (onBoard s.now w.rep w.nums (lowerRow q i)) value := by
  obtain ⟨v,trail,eq,_,top⟩ := head.rowData
  obtain ⟨j,k,tail,rfl,atK,row,lt⟩ := member.memberRow ok top.tag True.intro eq
  refine ⟨_,rfl,number_iff.mpr ⟨tail.length,.pair .atom (.slots (k :: tail)),rfl,?_⟩⟩
  apply Valid.conj
  · apply (lt_iff (w := w.numCons tail.length) (a := .var 0) (b := subTerm nextVar q)).mpr
    refine ⟨?_,rfl⟩
    change tail.length < (subTerm nextVar q).eval (tail.length :: w.nums)
    rw [evalNext]
    exact lt
  · change Valid N check L s (.row (.val tail.length) (atRef s w i)) _
    rw [atK]
    exact .row row

end TimeTravelZF.Aux.Replay
