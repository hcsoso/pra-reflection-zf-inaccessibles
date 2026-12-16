import PRAProver.Metatheory.PRA.Defs
import TimeTravelZF.TripAgreementProofTreePathOutput

/- Optional comparison against the pinned external syntax. -/
set_option autoImplicit false
namespace Pilot
open TimeTravelZF.Arithmetic TimeTravelZF.Arithmetic.PRLogic
open TimeTravelZF.Aux.Replay.Numeric.Internal.TreeScan.Travel
open Inputs Agreement.ProofTree.Path
variable {m n : Nat}

def program : {m : Nat} → Primrec m → Program m
  | _, .zero => .zero 0
  | _, .succ => .succ
  | _, .proj i => .proj i
  | _, .comp f gs => .comp (program f) (Test.pack fun i => program (gs i))
  | _, .prec f g => .recNat (program f) (program g)

def term : {n : Nat} → _root_.PRA.Term n → Term n
  | _, .var i => .var i
  | _, .app f xs => .app (program f) fun i => term (xs i)

theorem subst (x : _root_.PRA.Term m) (σ : Fin m → _root_.PRA.Term n) :
    term (x.subst σ) = (term x).subst (fun i => term (σ i)) := by
  induction x with
  | var => rfl
  | app f xs ih =>
    simp only [_root_.PRA.Term.subst,term,Term.subst]
    exact congrArg (Term.app (program f)) (funext (fun i => ih i σ))

variable {Δ : List (Formula n)}
def compose {k : Nat} (f : Primrec m) (gs : Fin m → Primrec k) (xs : Fin k → Term n) :
    TimeTravelZF.Arithmetic.PRA.Proof Δ (.eq (.app (program (.comp f gs)) xs)
      (.app (program f) fun i => .app (program (gs i)) xs)) := by
  have eq := funext (Test.unpack xs (fun i => program (gs i)))
  rw [← eq]
  exact .equation (.comp (program f) (Test.pack (fun i => program (gs i))) xs)

def condP : Primrec 3 := .prec (.proj 0) (.proj 3)
abbrev T := _root_.PRA.Term
def branch (x y z : T n) := _root_.PRA.Term.app₃ condP x y z
theorem branchEq (x y z : T n) : term (branch x y z) = Agreement.ProofTree.Path.pick (term x) (term y) (term z) := by
  unfold branch _root_.PRA.Term.app₃ Agreement.ProofTree.Path.pick Term.ternary
  rw [term]
  apply congrArg (Term.app Program.ifZero)
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  refine Fin.cases rfl (fun k => ?_) j
  exact Fin.cases rfl (fun l => Fin.elim0 l) k

def mask : T 5 := branch (.var 0) (.var 3)
  (branch (.var 1) (.var 3) (branch (.var 2) (.var 3) (.var 4)))

def inputs (i j k a z : Term n) : Fin 5 → Term n :=
  Fin.cases i (Fin.cases j (Fin.cases k (Fin.cases a (Fin.cases z Fin.elim0))))

theorem same (i j k a z : Term n) :
    (term mask).subst (inputs i j k a z) = firstChild i j k a z := by
  have e : term mask = firstChild (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) := by
    simp only [mask,branchEq,firstChild,term]
  rw [e]
  simp only [firstChild,Agreement.ProofTree.Path.pick,Term.subst_ternary,Term.subst]
  rfl

def compiled (i j k a z : Term n) :
    TimeTravelZF.Arithmetic.PRA.Proof Δ (.eq (.app (Test.term (term mask)) (inputs i j k a z))
      (firstChild i j k a z)) := by
  rw [← same]
  exact Test.termEq _ _

/-- Use the translated selector in a certificate for the same child read.
All three failed tests must discard the left lookup, regardless of its value. -/
def leftRead (f a : Term n) :=
  Term.app (Test.term (term mask)) (inputs (gap f 9) (gap f 10) (gap f 11) a .zero)

def checkedLeft {f a b u w : Term n}
    (h : TimeTravelZF.Arithmetic.PRA.Proof Δ (children f a b u w)) :
    TimeTravelZF.Arithmetic.PRA.Proof Δ (.eq (leftRead f a) u) :=
  (compiled _ _ _ _ _).eqTrans (.conjLeft h)

def terminalRead {f : Term n}
    (h : TimeTravelZF.Arithmetic.PRA.Proof Δ (Archive.Links.Cert.terminalTag f)) (a b : Term n) :
    TimeTravelZF.Arithmetic.PRA.Proof Δ (.eq (leftRead f a) .zero) :=
  checkedLeft (terminal h a b)

#print axioms terminalRead
#print axioms subst
#print axioms compose
#print axioms compiled
end Pilot
