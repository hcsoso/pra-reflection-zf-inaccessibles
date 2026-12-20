import TimeTravelZF.CertificateSessionJournalWrite

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.UnaryRead
open Arithmetic Arithmetic.Program PRLogic PRA Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan TreeScan.Travel
open TreeScan.Travel.Inputs.Archive
variable {n : Nat} {Δ : List (Formula n)} {x g y z f c : Term n} {slot : Slot 2}
set_option maxHeartbeats 2000000



def scanZero (q : Program 3) : ArithmeticRow Δ (.eq (.unary (TreeScan.scan q) .zero) .zero) := by
  let σ : Fin 1 → Term n := Fin.cases .zero Fin.elim0
  let τ : Fin 2 → Term n := Fin.cases .zero (Fin.cases (.unary (table (TreeScan.step q)) .zero) Fin.elim0)
  have first := ArithmeticRow.binaryApp (Δ := Δ) (TreeScan.step q) (ArithmeticRow.project σ 0)
    (.refl (.app (table (TreeScan.step q)) σ))
  have h : ArithmeticRow Δ (.eq (.app (.zero 2) τ) .zero) :=
    ⟨.equation (.zero τ),fun _ _ => trivial⟩
  refine first.eqTrans (.eqTrans (.ternaryApp .ifZero (.project τ 0) h (.refl _)) ?_)
  exact ⟨zeroBranch _ _,fun d _ => (Slot.safeTrans d _ _).mpr ⟨trivial,trivial⟩⟩

def passLaw (x g y : Term n) :=
  Formula.imp (.eq (gateResult x g y) .one) (.eq y .one)

def passProof (x g y : Term n) : Proof [] (passLaw x g y) :=
  .impIntro (.conjRight (acceptZero (.conjRight (acceptZero assumeEq))))

def live (gt : 3 < slot.arity) (q : Program 3) (x g : Term n)
    (h : Procedure slot Δ (TreeScan.provesAt q x g)) : Procedure slot Δ (nonzeroTerm x) := by
  let A : Formula 3 := passLaw (.var 0) (.var 1) (.var 2)
  let σ : Fin 3 → Term n := Fin.cases x (Fin.cases g (Fin.cases (.unary (TreeScan.scan q) x) Fin.elim0))
  have b : Slot.formulaPeak A < 4 := by decide
  have r : Procedure slot Δ (A.subst σ) := .fixed σ (passProof _ _ _) (Nat.lt_of_lt_of_le b gt)
  simp only [A,passLaw,gateResult,Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Term.subst_one,Term.subst] at r
  have accepted : Procedure slot Δ (.eq (.unary (TreeScan.scan q) x) .one) :=
    r.impElim (.chainEq gt (.small gt (evaluate q x g).symmEq) h)
  refine .impElim (.small gt ?_) accepted
  refine .impIntro (.impIntro (.impElim ⟨.succNotZero .zero,fun _ _ => trivial⟩ ?_))
  exact .eqTrans (ArithmeticRow.symmEq (.logical (.premise (.succ .zero))))
    (.eqTrans (.unary (TreeScan.scan q) (.logical (.premise .zero))) (scanZero q))

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.UnaryRead