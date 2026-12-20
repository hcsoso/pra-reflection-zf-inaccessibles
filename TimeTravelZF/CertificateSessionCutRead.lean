import TimeTravelZF.CertificateSessionWitness

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.UnaryRead
open Arithmetic Arithmetic.Program PRLogic PRA Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan TreeScan.Travel
open TreeScan.Travel.Inputs.Archive
variable {n : Nat} {Δ : List (Formula n)} {x g y z f c : Term n} {slot : Slot 2}
set_option maxHeartbeats 2000000



def cutLaw (σ : Fin 4 → Term n) :=
  let x := σ 0
  let g := σ 1
  let f := argument x
  Formula.imp (readAt cutRule x g (σ 2) (σ 3))
    (.conj (.eq x (cutCell f g (TreeScan.lhs x) (TreeScan.rhs x)))
      (.conj (.eq (gateResult (TreeScan.lhs x) (TreeScan.push f g) (σ 2)) .one)
        (.eq (gateResult (TreeScan.rhs x) (deniedCtx f g) (σ 3)) .one)))

def cutProof (σ : Fin 4 → Term n) : Proof [] (cutLaw σ) := by
  let x := σ 0
  let g := σ 1
  let A := readAt cutRule x g (σ 2) (σ 3)
  have h : Proof [A] A := .logical (.premise .zero)
  have p := (cutTest x (argument x) g (TreeScan.lhs x) (TreeScan.rhs x) (σ 2) (σ 3)
    (.refl _) (.conjLeft h) (.refl _) (.refl _)).elim (.conjRight h)
  have q := Proof.conjRight p
  have u := Proof.conjRight q
  have v := Proof.conjRight u
  exact .impIntro (.conjIntro (.conjLeft p) (.conjIntro
    (gatePass (.conjLeft q) (.conjLeft v)) (gatePass (.conjLeft u) (.conjRight v))))

set_option linter.unusedSimpArgs false in
theorem cutSub (σ : Fin 4 → Term n) : (cutLaw Term.var).subst σ = cutLaw σ := by
  simp only [cutLaw,readAt,gateResult,Formula.subst,cutCell,deniedCtx,
    TreeScan.ctx,TreeScan.lhs,TreeScan.rhs,argument,Stock.cellTerm,tl,instr,TreeScan.fields,
    hd,tagTerm,TreeScan.push,Term.subst_binary,Term.subst_ternary,Term.subst_unary,
    Term.subst_zero,Term.subst_one,Term.subst,Inaccessible.Deduction.Permanent.Merge.Reserve.History.numberSubst]
  all_goals rfl

def cutFacts (gt : 3 < slot.arity) (bound : Slot.formulaPeak (cutLaw Term.var) < slot.arity)
    {q : Program 3} (h : Procedure slot Δ (enabled cutRule q x g)) :
    Procedure slot Δ (.conj (.eq x (cutCell (argument x) g (TreeScan.lhs x) (TreeScan.rhs x)))
      (.conj (provesAt q (TreeScan.lhs x) (TreeScan.push (argument x) g))
        (provesAt q (TreeScan.rhs x) (deniedCtx (argument x) g)))) := by
  let σ : Fin 4 → Term n := Fin.cases x (input g (.unary (TreeScan.scan q) (TreeScan.lhs x))
    (.unary (TreeScan.scan q) (TreeScan.rhs x)))
  have rule : Procedure slot Δ (cutLaw σ) := by
    rw [← cutSub]
    exact .fixed σ (cutProof _) bound
  have facts := rule.impElim h
  exact join gt facts.conjLeft (join gt
    (.chainEq gt (.small gt (evaluate q _ _)) facts.conjRight.conjLeft)
    (.chainEq gt (.small gt (evaluate q _ _)) facts.conjRight.conjRight))

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.UnaryRead