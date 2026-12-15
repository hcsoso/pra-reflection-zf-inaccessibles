import TimeTravelZF.PasteProgram
import TimeTravelZF.ReplayProgram

/-! The same input is available at every guard. The numerical lookup can
therefore be reused wherever its result is needed. The continuation proof
may use that result only under a successful lookup hypothesis. -/

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic.Program.Trip
open Game Coding Stopping

private def result (p : Program 3) (ρ : Fin 3 → Nat) (a : List Board) (o : Option Board) :=
  p.eval ρ = Replay.saved State.code (o.map fun b => ⟨a,b⟩)

private def requireSlot (q k : Program 3) :=
  ifZero.apply₃ q (constNat 3 0) k

private def value (q : Program 3) := pred.apply₁ q

private theorem readRule {α : Type} {ρ : Fin 3 → Nat} {a : List Board}
    {o : Option α} {f : α → Option Board} {q k : Program 3} (enc : α → Nat)
    (h : q.eval ρ = optionNatCode (o.map enc))
    (next : ∀ v, (value q).eval ρ = enc v → result k ρ a (f v)) :
    result (requireSlot q k) ρ a (o >>= f) := by
  unfold result requireSlot
  rw [app₃, eval_ifZero, eval_constNat, h]
  cases o with
  | none => rfl
  | some v =>
    have hv : (value q).eval ρ = enc v := by
      rw [value, app₁, eval_pred, h]
      exact Nat.add_sub_cancel _ _
    rw [show optionNatCode ((some v).map enc) = enc v + 1 from rfl,
      ite_eq_right (Nat.succ_ne_zero _)]
    exact next v hv

private def check (p k : Program 3) := ifOne p k (constNat 3 0)

private theorem guardRule {ρ : Fin 3 → Nat} {a : List Board} {p k : Program 3}
    {P : Prop} [Decidable P] {f : Unit → Option Board}
    (h : p.eval ρ = 1 ↔ P) (next : result k ρ a (f ())) :
    result (check p k) ρ a ((guard P : Option Unit) >>= f) := by
  unfold result check
  rw [eval_ifOne, eval_constNat]
  by_cases hp : P
  · rw [ite_eq_left (h.mpr hp)]
    simpa [guard, hp, result] using next
  · rw [ite_eq_right (mt h.mp hp)]
    simp [guard, hp] <;> rfl

private def fstP (x : Program 3) := leftCode.apply₁ x
private def sndP (x : Program 3) := rightCode.apply₁ x
private def atP (xs i : Program 3) := Lists.lookup.apply₂ xs i
private def creditP (x : Program 3) := fstP (sndP (sndP x))
private def histP (x : Program 3) := sndP (sndP (sndP x))

variable {ρ : Fin 3 → Nat} {u v : Program 3} {i j : Nat}

private theorem fstEq (h : u.eval ρ = pair i j) : (fstP u).eval ρ = i := by
  rw [fstP, app₁, h, eval_leftCode, unpair_pair]

private theorem sndEq (h : u.eval ρ = pair i j) : (sndP u).eval ρ = j := by
  rw [sndP, app₁, h, eval_rightCode, unpair_pair]

private theorem atEq {α : Type} {enc : α → Nat} {xs : List α}
    (h : u.eval ρ = listCode enc xs) (hi : v.eval ρ = i) :
    (atP u v).eval ρ = optionNatCode (xs[i]?.map enc) := by
  rw [atP, app₂, h, hi, Lists.eval_lookup]

private def companions (x y key upper first mark : Program 3) :=
  andP (andP (Lists.companionTest.apply₃ x key upper) (fstP first))
    (Lists.companionTest.apply₃ y first mark)

private theorem companionEq {x y key upper first mark : Program 3} {a b c d : Dot}
    (hx : x.eval ρ = i) (hy : y.eval ρ = j) (ha : key.eval ρ = a.code)
    (hb : upper.eval ρ = b.code) (hc : first.eval ρ = c.code) (hd : mark.eval ρ = d.code) :
    (companions x y key upper first mark).eval ρ = 1 ↔
      (companion i a b && c.roof && companion j c d) = true := by
  have roof : (fstP first).eval ρ = boolCode c.roof := fstEq (j :=
    pair c.tick (pair c.credit (listCode id c.hist))) hc
  have flag : boolCode c.roof = 1 ↔ c.roof = true := by cases c.roof <;> decide
  simp only [companions, eval_andP, app₃, hx, hy, ha, hb, hc, hd, roof,
    Lists.eval_companionTest, flag, Bool.and_eq_true]

private def admissibleP (n b x key pivot image : Program 3) :=
  let same := fstP (fstP (sndP b))
  let pos := ifLt (constNat 3 0) (creditP key) (constNat 3 1) (constNat 3 0)
  andP pos (andP (equalP (creditP pivot) n)
    (Lists.member.apply₂ same (pairCode.apply₂ image x)))

private theorem creditEq {d : Dot} (h : u.eval ρ = d.code) :
    (creditP u).eval ρ = d.credit := by
  simp only [creditP, fstP, sndP, app₁, h, Dot.code, eval_rightCode, eval_leftCode,
    unpair_pair]

private theorem admissibleEq {n b x key pivot image : Program 3} {a : Board}
    {d e : Dot} {N : Nat} (hn : n.eval ρ = N) (hb : b.eval ρ = a.code)
    (hx : x.eval ρ = i) (hd : key.eval ρ = d.code) (he : pivot.eval ρ = e.code)
    (hv : image.eval ρ = j) :
    (admissibleP n b x key pivot image).eval ρ = 1 ↔
      0 < d.credit ∧ e.credit = N ∧ a.same j i = true := by
  have same : (fstP (fstP (sndP b))).eval ρ = listCode edgeCode a.graph.same := by
    simp only [fstP, sndP, app₁, hb, Board.code, graphCode, eval_rightCode,
      eval_leftCode, unpair_pair]
  simp only [admissibleP, eval_andP, eval_equalP, eval_ifLt, eval_constNat, creditEq hd,
    creditEq he, app₂, hx, hn, hv, same, eval_pairCode, eval_same]
  by_cases h : 0 < d.credit <;> simp [h]

private def finish (pasteP archive past now key mark pivot slot z : Program 3) :=
  let p := pairCode.apply₂ key (pairCode.apply₂ mark
    (pairCode.apply₂ pivot (pairCode.apply₂ slot z)))
  succ.apply₁ (pairCode.apply₂ archive (pasteP.apply₃ past now p))

private theorem finishEq {archive past now key mark pivot slot z : Program 3}
    {a : List Board} {b c : Board} {d e f : Dot}
    (ha : archive.eval ρ = listCode Board.code a) (hb : past.eval ρ = b.code)
    (hc : now.eval ρ = c.code) (hd : key.eval ρ = d.code) (he : mark.eval ρ = e.code)
    (hf : pivot.eval ρ = f.code) (hi : slot.eval ρ = i) (hj : z.eval ρ = j) :
    result (finish pasteBoard archive past now key mark pivot slot z) ρ a
      (some (paste b c d e f i j)) := by
  have hp := eval_pasteBoard b c d e f i j
  unfold payload at hp
  simp only [result, finish, app₁, app₂, app₃, ha, hb, hc, hd, he, hf, hi, hj,
    eval_pairCode, hp]
  rfl

private def run (n archive now x z y t slot : Program 3) :=
  let ds := fstP now
  let k := atP ds x
  let u := atP ds z
  let f := atP ds y
  let m := atP ds t
  let p := atP archive (fstP (sndP (value m)))
  let v := atP (fstP (value p)) slot
  let w := atP (histP (value m)) slot
  requireSlot k <| requireSlot u <| requireSlot f <| requireSlot m <|
    check (companions x y (value k) (value u) (value f) (value m)) <|
    requireSlot p <| requireSlot v <| requireSlot w <|
    check (admissibleP n now x (value k) (value v) (value w)) <|
    finish pasteBoard archive (value p) now (value k) (value m) (value v) slot z

private theorem slotsEq {b : Board} (h : u.eval ρ = b.code) :
    (fstP u).eval ρ = listCode Dot.code b.dots := by
  unfold Board.code at h
  exact fstEq h

private theorem runEq {n archive now x z y t slot : Program 3} {s : State}
    {N X Z Y T J : Nat} (hn : n.eval ρ = N) (ha : archive.eval ρ = listCode Board.code s.archive)
    (hb : now.eval ρ = s.now.code) (hx : x.eval ρ = X) (hz : z.eval ρ = Z)
    (hy : y.eval ρ = Y) (ht : t.eval ρ = T) (hj : slot.eval ρ = J) :
    result (run n archive now x z y t slot) ρ s.archive (tripBoard N s X Z Y T J) := by
  unfold run tripBoard
  have ds := slotsEq hb
  refine readRule Dot.code (atEq ds hx) fun key hk => ?_
  refine readRule Dot.code (atEq ds hz) fun upper hu => ?_
  refine readRule Dot.code (atEq ds hy) fun first hf => ?_
  refine readRule Dot.code (atEq ds ht) fun mark hm => ?_
  refine guardRule (companionEq hx hy hk hu hf hm) ?_
  have tick : (fstP (sndP (value (atP (fstP now) t)))).eval ρ = mark.tick := by
    unfold Dot.code at hm
    exact fstEq (sndEq hm)
  have hist : (histP (value (atP (fstP now) t))).eval ρ = listCode id mark.hist := by
    simp only [histP, sndP, app₁, hm, Dot.code, eval_rightCode, unpair_pair]
  refine readRule Board.code (atEq ha tick) fun past hp => ?_
  refine readRule Dot.code (atEq (slotsEq hp) hj) fun pivot hv => ?_
  refine readRule id (atEq hist hj) fun image hw => ?_
  refine guardRule (admissibleEq hn hb hx hk hv hw) ?_
  exact finishEq ha hp hb hk hm hv hj hz

def program : Program 3 :=
  let p := Program.proj (n := 3) 2
  run (.proj 0) (fstP (.proj 1)) (sndP (.proj 1)) (fstP p) (fstP (sndP p))
    (fstP (sndP (sndP p))) (fstP (sndP (sndP (sndP p)))) (sndP (sndP (sndP (sndP p))))

theorem correct (N : Nat) (s : State) (x z y t j : Nat) :
    program.eval (three N s.code (pair x (pair z (pair y (pair t j))))) =
      Replay.saved State.code (trip N s x z y t j) := by
  let ρ := three N s.code (pair x (pair z (pair y (pair t j))))
  have hs : (Program.proj 1).eval ρ = pair (listCode Board.code s.archive) s.now.code := rfl
  have h : (Program.proj 2).eval ρ = pair x (pair z (pair y (pair t j))) := rfl
  exact runEq (s := s) (n := .proj 0) (N := N) rfl (fstEq hs) (sndEq hs)
    (fstEq h) (fstEq (sndEq h)) (fstEq (sndEq (sndEq h)))
    (fstEq (sndEq (sndEq (sndEq h)))) (sndEq (sndEq (sndEq (sndEq h))))

end TimeTravelZF.Arithmetic.Program.Trip
