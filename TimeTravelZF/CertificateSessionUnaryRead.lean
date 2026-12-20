import TimeTravelZF.CertificateSessionPairChoice

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.UnaryRead
open Arithmetic Arithmetic.Program PRLogic PRA Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan TreeScan.Travel
open TreeScan.Travel.Inputs.Archive
variable {n : Nat} {Δ : List (Formula n)} {x g y z f c : Term n} {slot : Slot 2}
set_option maxHeartbeats 2000000


def gateResult (x g y : Term n) :=
  let u := Term.unary contextOf x
  Term.ternary .ifZero (.binary .sub u g)
    (.ternary .ifZero (.binary .sub g u) y .zero) .zero

def evaluate (q : Program 3) (x g : Term n) :
    ArithmeticRow Δ (.eq (.binary (checkAt q) x g) (gateResult x g (.unary (TreeScan.scan q) x))) := by
  let σ : Fin 2 → Term n := Fin.cases x (Fin.cases g Fin.elim0)
  have a : ArithmeticRow Δ (.eq (.app (.proj 0) σ) x) :=
    ⟨.equation (.proj 0 σ),fun _ _ => trivial⟩
  have b : ArithmeticRow Δ (.eq (.app (.proj 1) σ) g) :=
    ⟨.equation (.proj 1 σ),fun _ _ => trivial⟩
  have u := ArithmeticRow.unaryApp contextOf a
  have zero : ArithmeticRow Δ (.eq (.app (.zero 2) σ) .zero) :=
    ⟨.equation (.zero σ),fun _ _ => trivial⟩
  exact .ternaryApp .ifZero (.binaryApp .sub u b)
    (.ternaryApp .ifZero (.binaryApp .sub b u) (.unaryApp (TreeScan.scan q) a) zero) zero

def gatePass (same : Proof Δ (.eq (TreeScan.ctx x) g)) (ok : Proof Δ (.eq y .one)) :
    Proof Δ (.eq (gateResult x g y) .one) := by
  have e := (contextEq x).eqTrans same
  have u := (mapTwo .sub e (.refl _)).eqTrans (diffSelf _)
  have v := (mapTwo .sub (.refl _) e).eqTrans (diffSelf _)
  have inner := (mapThree .ifZero v ok (.refl .zero)).eqTrans (zeroBranch _ _)
  exact (mapThree .ifZero u inner (.refl .zero)).eqTrans (zeroBranch _ _)

def readAt (test : Program 3) (x g y z : Term n) :=
  Formula.conj (.eq (TreeScan.ctx x) g) (.eq (.ternary test x y z) .one)

def reports (j : Nat) (x g y f c : Term n) :=
  Formula.conj (.eq x (unaryCell j (argument x) g (TreeScan.lhs x)))
    (.conj (Travel.mem g f) (.eq (gateResult (TreeScan.lhs x) c y) .one))

def decode {j : Nat} {principal child : Program 2}
    (h : Proof Δ (readAt (unaryRule j principal child) x g y z))
    (ef : Proof Δ (.eq (.binary principal (argument x) g) f))
    (ec : Proof Δ (.eq (.binary child (argument x) g) c)) :
    Proof Δ (reports j x g y f c) := by
  have u := (unaryTest j principal child x (argument x) g (TreeScan.lhs x) y z f c
    (.refl _) (.conjLeft h) (.refl _) ef ec).elim (.conjRight h)
  have t := Proof.conjRight u
  have v := Proof.conjRight t
  exact .conjIntro (.conjLeft u) (.conjIntro (Links.memberBridge (.conjLeft t))
    (gatePass (.conjLeft v) (.conjRight v)))

def unpackCtx (x g : Term n) :=
  TreeScan.push (fst (argument x)) (TreeScan.push (snd (argument x)) g)

def witnessCtx (x g : Term n) := TreeScan.push (argument x) (imageOf Commute.targetLift g)

def law (σ : Fin 4 → Term n) :=
  let x := σ 0
  let g := σ 1
  let y := σ 2
  let z := σ 3
  Formula.conj (.imp (readAt unpackRule x g y z)
    (reports 3 x g y (tagTerm 9 (argument x)) (unpackCtx x g)))
    (.imp (readAt witnessRule x g y z)
      (reports 6 x g y (tagTerm 10 (argument x)) (witnessCtx x g)))

def proof (σ : Fin 4 → Term n) : Proof [] (law σ) := by
  refine .conjIntro (.impIntro (decode (j := 3) (principal := unpackP) (child := bothP)
    (.logical (.premise .zero)) (unpackEq _ _) (bothEq _ _))) (.impIntro ?_)
  let xs : Fin 2 → Term n := Fin.cases (argument (σ 0)) (Fin.cases (σ 1) Fin.elim0)
  let Γ := [readAt witnessRule (σ 0) (σ 1) (σ 2) (σ 3)]
  have h : Proof Γ (.eq (.app (.proj 0) xs) (argument (σ 0))) := .equation (.proj 0 xs)
  have t : Proof Γ (.eq (.app (.proj 1) xs) (σ 1)) := .equation (.proj 1 xs)
  exact decode (j := 6) (principal := Lowering.fixed 10 (.proj 0)) (child := witnessChild)
    (.logical (.premise .zero)) (TreeScan.fixedEq 10 h)
    (binaryComp .nodeCode _ _ xs h (unaryComp (imageP Commute.targetLift) _ xs t))

set_option linter.unusedSimpArgs false in
theorem lawSub (σ : Fin 4 → Term n) : (law Term.var).subst σ = law σ := by
  simp only [law,readAt,reports,gateResult,unpackCtx,witnessCtx,Formula.subst,Travel.mem,
    TreeScan.ctx,TreeScan.lhs,argument,unaryCell,Stock.cellTerm,tl,instr,TreeScan.fields,
    hd,tagTerm,imageOf,TreeScan.push,fst,snd,Term.subst_binary,Term.subst_ternary,
    Term.subst_unary,Term.subst_zero,Term.subst_one,Term.subst,Inaccessible.Deduction.Permanent.Merge.Reserve.History.numberSubst]
  all_goals rfl

def instanceAt (bound : Slot.formulaPeak (law Term.var) < slot.arity)
    (q : Program 3) (x g : Term n) :
    Procedure slot Δ (law (Fin.cases x (input g (.unary (TreeScan.scan q) (TreeScan.lhs x))
      (.unary (TreeScan.scan q) (TreeScan.rhs x))))) := by
  rw [← lawSub]
  exact .fixed _ (proof _) bound

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.UnaryRead