import TimeTravelZF.TripAgreementProofTreeDepthLedgerPhysicalTransfer

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}

namespace Physical

def check (s y f i j : Term n) :=
  Formula.conj (atFrame s y f)
    (.conj (.imp (.eq (hd f) (.numeral 9)) (.conj (.eq i .one) (.eq j .one)))
      (.conj (.imp (.eq (hd f) (.numeral 10)) (.eq i .one))
        (.imp (.eq (hd f) (.numeral 11)) (.eq i .one))))

def schema : Formula 5 := check (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
theorem free : QuantifierFree schema := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _

def vals (s y f i j : Term n) : Fin 5 → Term n :=
  Fin.cases s (Fin.cases y (Fin.cases f (Fin.cases i (Fin.cases j Fin.elim0))))

theorem inst (s y f i j : Term n) :
    schema.subst (vals s y f i j) = check s y f i j := by
  simp only [schema,vals,check,atFrame,entry,Facts.pt,boundedSame,boundedEdge,
    count,dots,size,Travel.graph,Birth.below,Birth.diagram,Env.obj,Env.get,Internal.lower,
    mem,lhs,rhs,hd,tl,pair,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,
    Term.numeral,Term.subst_zero,Term.subst_one,Term.subst,Fin.cases_zero]
  all_goals rfl

def fields : Arguments 3 5 :=
  let i : Program 3 := .proj 0
  let h := tagP i
  let get := fun (a : Program 1) => readTable.apply₃ i (.proj 1) (a.apply₁ (bodyP i))
  .cons (.proj 2) (.cons (leftCode.apply₁ (rightCode.apply₁ (rightCode.apply₁ h)))
    (.cons (leftCode.apply₁ h) (.cons (get leftCode) (.cons (get rightCode) .nil))))

def step : Program 3 := .comp (Test.code schema) fields
def value (s c : Term n) := Term.binary (paramCourse step) c s
def ok (s c : Term n) := Formula.eq (value s c) .one

def equation (s f x y z a b : Term n) :
    Proof Δ (.eq (value s (node (header f x y z) a b))
      (.app (Test.code schema) (vals s y f (value s a) (value s b)))) := by
  let h := header f x y z
  let i := node h a b
  let ys := input i (.binary (paramTable step) i s) s
  have data : Proof Δ (.eq (.app (.proj 0) ys) i) := .equation (.proj 0 ys)
  have head := (firstEq data).eqTrans (headEq _ _)
  have rest := (unaryComp .rightCode _ ys head).eqTrans (pairFields.right _ _)
  have info := (unaryComp .rightCode _ ys rest).eqTrans (pairFields.right _ _)
  have frame := (unaryComp .leftCode _ ys info).eqTrans (pairFields.left _ _)
  have kids := (moreEq data).eqTrans (tailEq _ _)
  have A := (unaryComp .leftCode _ ys kids).eqTrans (pairFields.left _ _)
  have B := (unaryComp .rightCode _ ys kids).eqTrans (pairFields.right _ _)
  have ca := (ternaryComp .readTable _ (.proj 1) _ ys data (.equation (.proj 1 ys)) A).eqTrans
    (paramRead step s (leftSmaller h a b))
  have cb := (ternaryComp .readTable _ (.proj 1) _ ys data (.equation (.proj 1 ys)) B).eqTrans
    (paramRead step s (rightSmaller h a b))
  refine (courseEquation step i s).eqTrans ?_
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ys fields)
    (ys := vals s y f (value s a) (value s b)) (.equation (.comp _ fields ys)) ?_
  have cfg : Proof Δ (.eq (.app (.proj 2) ys) s) := .equation (.proj 2 ys)
  exact consEq cfg (consEq frame (consEq ((unaryComp .leftCode _ ys head).eqTrans (pairFields.left _ _))
    (consEq ca (consEq cb (fun j => Fin.elim0 j)))))

def read (tree : Proof Δ (valid N p s log y f x c)) (guard : Proof Δ (ok s c)) :
    Proof Δ (check s y f (value s (lhs c)) (value s (rhs c))) := by
  have e := (mapTwo (paramCourse step) (Proof.conjLeft tree).symmEq (.refl s)).eqTrans guard
  rw [← inst]
  exact (Test.correct _ free).take ((equation _ _ _ _ _ _ _).symmEq.eqTrans e)

def make (y z : Term n) (h : Proof Δ (check s y f (value s a) (value s b))) :
    Proof Δ (ok s (node (header f x y z) a b)) := by
  rw [← inst] at h
  exact (equation _ _ _ _ _ _ _).eqTrans ((Test.correct _ free).give h)



def other {q : Nat} (z : q ≠ 0) (a : q ≠ 1) (b : q ≠ 2) :
    Proof Δ (atFrame s y (tagTerm q f)) :=
  .conjIntro (inactive z) (.conjIntro (inactive a) (inactive b))

def terminal (stop : Proof Δ (Cert.terminalTag f)) (h : Proof Δ (atFrame s y f)) :
    Proof Δ (ok s (node (header f x y z) .zero .zero)) :=
  make _ _ (.conjIntro h (.conjIntro
    (.impIntro (.absurd (.impElim (PRA.under _ (.conjLeft stop)) assumeEq)))
    (.conjIntro
      (.impIntro (.absurd (.impElim (PRA.under _ (.conjLeft (.conjRight stop))) assumeEq)))
      (.impIntro (.absurd (.impElim (PRA.under _ (.conjRight (.conjRight stop))) assumeEq))))))

def leaf {q : Nat} (lt : q < 9) (h : Proof Δ (atFrame s y (tagTerm q f))) :
    Proof Δ (ok s (node (header (tagTerm q f) x y z) .zero .zero)) :=
  make _ _ (.conjIntro h (.conjIntro (inactive (by omega))
    (.conjIntro (inactive (by omega)) (inactive (by omega)))))

def combine (l : Proof Δ (ok s a)) (r : Proof Δ (ok s b)) :
    Proof Δ (ok s (node (header (tagTerm 9 f) x y z) a b)) :=
  make _ _ (.conjIntro (other (by decide) (by decide) (by decide))
    (.conjIntro (.impIntro (PRA.under _ (.conjIntro l r)))
      (.conjIntro (inactive (by decide)) (inactive (by decide)))))

def object (l : Proof Δ (ok s a)) :
    Proof Δ (ok s (node (header (tagTerm 10 f) x y z) a b)) :=
  make _ _ (.conjIntro (other (by decide) (by decide) (by decide))
    (.conjIntro (inactive (by decide))
      (.conjIntro (.impIntro (PRA.under _ l)) (inactive (by decide)))))

def number (l : Proof Δ (ok s a)) :
    Proof Δ (ok s (node (header (tagTerm 11 f) x y z) a b)) :=
  make _ _ (.conjIntro (other (by decide) (by decide) (by decide))
    (.conjIntro (inactive (by decide))
      (.conjIntro (inactive (by decide)) (.impIntro (PRA.under _ l)))))

def split (tree : Proof Δ (valid N p s log y (tagTerm 9 f) x c)) (h : Proof Δ (ok s c)) :
    Proof Δ (.conj (ok s (lhs c)) (ok s (rhs c))) :=
  .impElim (.conjLeft (.conjRight (read tree h))) (headEq _ _)

def unpackObject (tree : Proof Δ (valid N p s log y (tagTerm 10 f) x c)) (h : Proof Δ (ok s c)) :
    Proof Δ (ok s (lhs c)) :=
  .impElim (.conjLeft (.conjRight (.conjRight (read tree h)))) (headEq _ _)

def unpackNumber (tree : Proof Δ (valid N p s log y (tagTerm 11 f) x c)) (h : Proof Δ (ok s c)) :
    Proof Δ (ok s (lhs c)) :=
  .impElim (.conjRight (.conjRight (.conjRight (read tree h)))) (headEq _ _)

end Physical
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
