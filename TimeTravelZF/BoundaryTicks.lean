import TimeTravelZF.BoundaryDrawProof
import TimeTravelZF.TripAgreementProofTreeDepthColorChecked
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Sequence
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Travel.Birth Zero.PR
variable {n : Nat} {Δ : List (Formula n)} {N s t a b c p x y i j k : Term n} {rel : Program 3}
namespace Ticks
open Travel.Inputs Travel.Inputs.Archive Travel.Agreement.ProofTree.Depth
variable {z d u v w : Term n}

def schema : Formula 1 := Color.Boards.valid (.var 0)
theorem free : QuantifierFree schema := .conj (.conj (.eq _ _) (.eq _ _)) (.eq _ _)
def recorded := Test.code schema

theorem inst (s : Term n) :
    schema.subst (Fin.cases s Fin.elim0) = Color.Boards.valid s := by
  simp only [schema,Color.Boards.valid,Color.Boards.board,Color.coherent,Color.valid,
    Color.Picture.all,Color.Boards.archive,Travel.dots,Entries.allAt,Travel.Inputs.passes,
    Travel.Inputs.bad,Travel.size,Travel.pair,Travel.graph,Travel.fst,Travel.snd,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst,Fin.cases_zero]

def encode (h : Proof Δ (Color.Boards.valid s)) :
    Proof Δ (.eq (.unary recorded s) .one) := by
  rw [← inst] at h
  exact (Test.correct _ free).give h

def decode (h : Proof Δ (.eq (.unary recorded s) .one)) :
    Proof Δ (Color.Boards.valid s) := by
  rw [← inst]
  exact (Test.correct _ free).take h

def agreeTime (h : Proof Δ (Color.Boards.valid s))
    (guard : Travel.Guards Δ N s x z y t j a b c d u v w) :
    Proof Δ (.eq (Travel.stamp v) (Travel.stamp a)) := by
  have here := Proof.conjLeft h
  exact Color.Picture.pivotTime (.conjLeft here)
    (Color.Picture.get (.conjRight here) guard.mark) guard.past guard.pivot guard.image
    guard.key guard.identified

def extra : Program 3 := recorded.apply₁ (pred.apply₁ (.proj 1))
def joint (rel : Program 3) := andP rel extra

def parts (rel : Program 3) (N s y : Term n) :
    Test.Reflects (Fin.cases N (Fin.cases (.unary .succ s) (Fin.cases y Fin.elim0)))
      (joint rel) (.conj (.eq (.ternary rel N (.unary .succ s) y) .one) (Color.Boards.valid s)) := by
  let xs : Fin 3 → Term n := Fin.cases N (Fin.cases (.unary .succ s) (Fin.cases y Fin.elim0))
  have e : ∀ {Γ : List (Formula n)}, Proof Γ (.eq (.app extra xs) (.unary recorded s)) :=
    fun {_} => unaryComp recorded _ xs ((unaryComp .pred (.proj 1) xs
      (.equation (.proj 1 xs))).eqTrans (predSucc s))
  exact Test.both ⟨fun h => h,fun h => h⟩
    ⟨fun h => e.eqTrans (encode h),fun h => decode (e.symmEq.eqTrans h)⟩

def join (h : Proof Δ (linked rel N (.unary .succ s) y))
    (valid : Proof Δ (Color.Boards.valid s)) :
    Proof Δ (linked (joint rel) N (.unary .succ s) y) :=
  .conjIntro (.conjLeft h) ((parts rel N s y).give (.conjIntro (.conjRight h) valid))

def split (h : Proof Δ (related (joint rel) N s t)) :
    Proof Δ (related rel N s t) × Proof Δ (Color.Boards.valid s) := by
  have r := (parts rel N s (.unary .succ t)).take h
  exact ⟨.conjLeft r,.conjRight r⟩

def rules (L : Pay.Rules rel) : Pay.Rules (joint rel) where
  view := fun h => L.view (split h).1
  insert := by
    intro n Δ N s t c x h ok
    exact join (L.insert N s t c x (split h).1 ok) (Color.Boards.birth _ _ (split h).2)
  roof := by
    intro n Δ N s t h
    exact join (L.roof N s t (split h).1) (Color.Boards.birth _ _ (split h).2)
  pay := by
    intro n Δ N s t x k c j h ctl
    have prepared := Color.Boards.transfer (prepareDots N s x k) (Travel.Agreement.prepareSame N s x k)
      (preparePages N s x k) (split h).2
    exact (parts rel _ _ _).give (.conjIntro (L.pay (split h).1 ctl) prepared)

def start (N : Term n) (h : Proof Δ (linked rel N (boards.pairing.first N) (boards.beginAt N))) :
    Proof Δ (linked (joint rel) N (boards.pairing.first N) (boards.beginAt N)) :=
  join h (Color.Boards.start N)

def trip (h : Proof Δ (related (joint rel) N s p))
    (guard : Travel.Guards Δ N s x z y t j a b c d u v w)
    (out : Proof Δ (linked rel N (.unary .succ (Travel.result s a d u v j z)) i)) :
    Proof Δ (linked (joint rel) N (.unary .succ (Travel.result s a d u v j z)) i) :=
  join out (Color.Boards.trip guard (split h).2)
end Ticks

end TimeTravelZF.Inaccessible.Deduction.Sequence
