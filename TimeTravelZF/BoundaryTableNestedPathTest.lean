import TimeTravelZF.BoundaryTableNestedPathRule

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Path
open PairRange

namespace Retain

namespace PhysicalReturn
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested renaming test → physicalTest
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Restore (relation)
open ObjectWalk
open Depth.Ledger.Floyd (boardClosed)
variable {k : Nat} {key H out : Term n}

def test (k : Nat) : Program 2 := .comp (Test.code (schema k)) selectors

set_option maxHeartbeats 1200000 in
def testEq (k : Nat) (N p s log key H d : Term n)
    (e : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g))) :
    Proof Δ (.eq (.binary (test k) (pair i d) (pair H (context N p s log key r)))
      (.app (Test.code (schema k)) (vals H d i N p s log key t v f x c h m y g (output H d i r)))) := by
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
  refine Proof.replaceArgs (f := Test.code (schema k)) (xs := argumentTerms ts selectors)
    (ys := vals H d i N p s log key t v f x c h m y g (output H d i r))
    (.equation (.comp _ selectors ts)) ?_
  exact consEq cap (consEq fuel (consEq path (consEq A (consEq B (consEq C (consEq D (consEq K (
      consEq T (consEq V (consEq F (consEq X (consEq J (consEq G (consEq M (consEq Y (consEq Z (consEq O (fun j => Fin.elim0 j))))))))))))))))))

def extract (q : Proof Δ (query (test k) H (context N p s log key r) d i))
    (e : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g))) :
    Proof Δ (rule k H d i N p s log key t v f x c h m y g (output H d i r)) := by
  rw [← inst k]
  exact (Test.correct _ (free k)).take ((testEq k _ _ _ _ _ _ _ e).symmEq.eqTrans q)

def submit (e : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g)))
    (h₀ : Proof Δ (rule k H d i N p s log key t v f x c h m y g (output H d i r))) :
    Proof Δ (query (test k) H (context N p s log key r) d i) := by
  rw [← inst k] at h₀
  exact (testEq k _ _ _ _ _ _ _ e).eqTrans ((Test.correct _ (free k)).give h₀)


end PhysicalReturn
end Retain
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
