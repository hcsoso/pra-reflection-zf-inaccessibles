import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationReads

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA
variable {n : Nat} {Δ : List (Formula n)}
namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}
namespace ProofTree.Path.Retain.Related.Instantiation
open Inputs Inputs.Archive Inputs.Archive.Links ObjectWalk
open Arithmetic.Certificate
open Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Assembly
open Cert (header pointer)
open Cert.Vault.Correspondence (agreement)
set_option maxRecDepth 6500
set_option maxHeartbeats 650000


namespace ShiftLink
open NumberFormula (restrictSlots nextSlots initialSlots)

variable (op : Program 3)

def depth (y t : Term n) := Term.binary .sub (size (Env.nums y)) (fst t)
def law (t v f y g : Term n) :=
  Formula.conj (NumberLift.fixed f) (.conj (.eq (D op (snd t) f (depth y t)) g)
    (.conj (.eq (Env.obj y) (Env.obj v)) (.conj (Internal.lower (size (Env.nums y)) (fst t))
      (reads f (depth y t) (snd t) (Env.nums y) (Env.nums v)))))
def schema : Formula 5 := law op (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
theorem plain : QuantifierFree (schema op) := by
  repeat' first | apply QuantifierFree.conj | exact .eq _ _
def args (t v f y g : Term n) : Fin 5 → Term n :=
  Fin.cases t (Fin.cases v (Fin.cases f (Fin.cases y (Fin.cases g Fin.elim0))))

theorem inst (t v f y g : Term n) :
    (schema op).subst (args t v f y g) = (law op) t v f y g := by
  simp only [schema,law,args,depth,size,Env.obj,Env.nums,NumberLift.fixed,Opening.R,Evaluation.raw,
    AddressCode.quoted,D,Ternary.run,Term.subst_ternary,reads,Env.get,NumberLift.term,Elevate.num,Consistency.num,fst,snd,SlotMap.reads,SlotMap.args,Inputs.passes,Inputs.bad,
    Internal.lower,pair,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst]
  rfl

def fields : Arguments 2 5 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let e : Program 2 := .proj 1
  .cons (L (.proj 0)) (.cons (L (L e)) (.cons (R (L e)) (.cons (L (R e)) (.cons (R (R e)) .nil))))
def code : Program 2 := .comp (Test.code (schema op)) fields

def testEq (t h v f y g : Term n) :
    Proof Δ (.eq (.binary (code op) (pair t h) (pair (pair v f) (pair y g)))
      (.app (Test.code (schema op)) (args t v f y g))) := by
  let ys : Fin 2 → Term n := Fin.cases (pair t h) (Fin.cases (pair (pair v f) (pair y g)) Fin.elim0)
  have A : Proof Δ (.eq (.app (.proj 0) ys) (pair t h)) := .equation (.proj 0 ys)
  have B : Proof Δ (.eq (.app (.proj 1) ys) (pair (pair v f) (pair y g))) := .equation (.proj 1 ys)
  have C := (unaryComp .leftCode _ ys B).eqTrans (pairFields.left _ _)
  have F := (unaryComp .rightCode _ ys B).eqTrans (pairFields.right _ _)
  refine Proof.replaceArgs (f := Test.code (schema op)) (xs := argumentTerms ys fields)
    (ys := args t v f y g) (.equation (.comp _ fields ys)) ?_
  exact Annotation.consEq ((unaryComp .leftCode _ ys A).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .leftCode _ ys C).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .rightCode _ ys C).eqTrans (pairFields.right _ _))
    (Annotation.consEq ((unaryComp .leftCode _ ys F).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .rightCode _ ys F).eqTrans (pairFields.right _ _))
    (fun i => Fin.elim0 i)))))

def give (h : Term n) (ok : Proof Δ ((law op) t v f y g)) :
    Proof Δ (Related.link (code op) t h v f y g) := by
  rw [← (inst op)] at ok
  exact ((testEq op) _ _ _ _ _ _).eqTrans ((Test.correct _ (plain op)).give ok)

def take (ok : Proof Δ (Related.link (code op) t h v f y g)) : Proof Δ ((law op) t v f y g) := by
  rw [← (inst op)]
  exact (Test.correct _ (plain op)).take (((testEq op) t h v f y g).symmEq.eqTrans ok)

structure Frame (Δ : List (Formula n)) (t v f y g : Term n) where
  reg : Proof Δ (NumberLift.fixed f)
  target : Proof Δ (.eq (D op (snd t) f (depth y t)) g)
  objects : Proof Δ (.eq (Env.obj y) (Env.obj v))
  room : Proof Δ (Internal.lower (size (Env.nums y)) (fst t))
  rd : Proof Δ (reads f (depth y t) (snd t) (Env.nums y) (Env.nums v))

def frame (ok : Proof Δ (Related.link (code op) t h v f y g)) : Frame op Δ t v f y g :=
  let e := (take op) ok
  ⟨e.conjLeft,e.conjRight.conjLeft,e.conjRight.conjRight.conjLeft,
    e.conjRight.conjRight.conjRight.conjLeft,e.conjRight.conjRight.conjRight.conjRight⟩

end ShiftLink
end ProofTree.Path.Retain.Related.Instantiation
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
