import TimeTravelZF.TripAgreementProofTreePathRetainRule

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
namespace Path
open PairRange

namespace Retain

variable {key H out : Term n} {rev : Bool} {op : Program 2}
def context (N p s log key r : Term n) :=
  pair (pair N p) (pair (pair s log) (pair key r))

def output (H d i r : Term n) := runAt branch assemble (addr H d i) r

def selectors : Arguments 2 18 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let H := L (.proj 1)
  let z := R (.proj 1)
  let r := R (R (R z))
  let d := R (.proj 0)
  let i := L (.proj 0)
  let q := (paramCourse (decodeStep branch)).apply₂ i r
  let aux := R (R (R q))
  let cap := limitCode.apply₂ H (constNat 2 1)
  let pos := pairCode.apply₂ i (add.apply₂ cap d)
  let out := (paramCourse (foldStep branch assemble)).apply₂ pos r
  .cons (H)
    (.cons (d)
    (.cons (i)
    (.cons (L (L z))
    (.cons (R (L z))
    (.cons (L (L (R z)))
    (.cons (R (L (R z)))
    (.cons (L (R (R z)))
    (.cons (L (L q))
    (.cons (R (L q))
    (.cons (L (L (R q)))
    (.cons (R (L (R q)))
    (.cons (L (R (R q)))
    (.cons (L (L aux))
    (.cons (R (L aux))
    (.cons (L (R aux))
    (.cons (R (R aux))
    (.cons (out)
    .nil)))))))))))))))))
def test (rev : Bool) (op : Program 2) : Program 2 := .comp (Test.code (schema rev op)) selectors

def L {ts : Fin 2 → Term n} {P : Program 2}
    (e : Proof Δ (.eq (.app P ts) (pair a b))) :
    Proof Δ (.eq (.app (leftCode.apply₁ P) ts) a) :=
  (unaryComp .leftCode _ ts e).eqTrans (pairFields.left _ _)
def R {ts : Fin 2 → Term n} {P : Program 2}
    (e : Proof Δ (.eq (.app P ts) (pair a b))) :
    Proof Δ (.eq (.app (rightCode.apply₁ P) ts) b) :=
  (unaryComp .rightCode _ ts e).eqTrans (pairFields.right _ _)

set_option maxHeartbeats 1200000 in
def testEq (rev : Bool) (op : Program 2) (N p s log key H d : Term n)
    (e : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g))) :
    Proof Δ (.eq (.binary (test rev op) (pair i d) (pair H (context N p s log key r)))
      (.app (Test.code (schema rev op)) (vals H d i N p s log key t v f x c h m y g (output H d i r)))) := by
  let ts := binaryArgs (pair i d) (pair H (context N p s log key r))
  have x0 : Proof Δ (.eq (.app (.proj 0) ts) (pair i d)) := .equation (.proj 0 ts)
  have x1 : Proof Δ (.eq (.app (.proj 1) ts) (pair H (context N p s log key r))) := .equation (.proj 1 ts)
  have cap := L x1
  have z := R x1
  have path := L x0
  have fuel := R x0
  have A := L (L z)
  have B := R (L z)
  have C := L (L (R z))
  have D := R (L (R z))
  have K := L (R (R z))
  have seed := R (R (R z))
  have q := (binaryComp (paramCourse (decodeStep branch)) _ _ ts path seed).eqTrans e
  have aux := R (R (R q))
  have T := L (L q)
  have V := R (L q)
  have F := L (L (R q))
  have X := R (L (R q))
  have J := L (R (R q))
  have G := L (L aux)
  have M := R (L aux)
  have Y := L (R aux)
  have Z := R (R aux)
  have lim := binaryComp limitCode _ (constNat 2 1) ts cap
    (unaryComp .succ (.zero 2) ts (.equation (.zero ts)))
  have pos := binaryComp .pairCode _ _ ts path (binaryComp .add _ _ ts lim fuel)
  have O := binaryComp (paramCourse (foldStep branch assemble)) _ _ ts pos seed
  refine Proof.replaceArgs (f := Test.code (schema rev op)) (xs := argumentTerms ts selectors)
    (ys := vals H d i N p s log key t v f x c h m y g (output H d i r))
    (.equation (.comp _ selectors ts)) ?_
  exact consEq cap (consEq fuel (consEq path (consEq A (consEq B (consEq C (consEq D (consEq K (
      consEq T (consEq V (consEq F (consEq X (consEq J (consEq G (consEq M (consEq Y (consEq Z (consEq O (fun j => Fin.elim0 j))))))))))))))))))

def extract (q : Proof Δ (query (test rev op) H (context N p s log key r) d i))
    (e : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g))) :
    Proof Δ (rule rev op H d i N p s log key t v f x c h m y g (output H d i r)) := by
  rw [← inst rev op]
  exact (Test.correct _ (free rev op)).take ((testEq rev op _ _ _ _ _ _ _ e).symmEq.eqTrans q)

def submit (e : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g)))
    (h₀ : Proof Δ (rule rev op H d i N p s log key t v f x c h m y g (output H d i r))) :
    Proof Δ (query (test rev op) H (context N p s log key r) d i) := by
  rw [← inst rev op] at h₀
  exact (testEq rev op _ _ _ _ _ _ _ e).eqTrans ((Test.correct _ (free rev op)).give h₀)

end Retain
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
