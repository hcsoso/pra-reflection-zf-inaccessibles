import TimeTravelZF.BoundarySupplyHigherDispatch
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.ByTable
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid Travel.Agreement
open Inputs Inputs.Archive Inputs.Archive.Links Inputs.Archive.Links.Cert
open Cert.Vault.Special
open Vault.Correspondence (agreement)
open Exit Reindex Lowering Placement Funding Annotation
open Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth (recordAt sourceTable)
variable {n : Nat} {Δ : List (Formula n)}
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}
variable {log table ctx xs ann refs ms tag : Term n}

/-- At zero boundaries the two compilers use the same initial context. -/
def zeroTable (p : Term n) : Proof Δ (.eq (sourceTable 0 p) (Reindex.tableAt p)) := by
  let ys : Fin 1 → Term n := Fin.cases p Fin.elim0
  have e := unaryComp (Δ := Δ) lowerCode _ ys (Script.compilerEquation Source.sourceBuilder p)
  exact mapOne tableCode ((Theory.Compile.refutationEq 0 p).eqTrans e.symmEq)

def zeroTableInPRA : Proof (n := 0) [] (.all (.eq (sourceTable 0 (.var 0)) (Reindex.tableAt (.var 0)))) :=
  .allIntro (zeroTable _)

/-- Only a nonzero continuation needs a row of the issuing program's table. -/
def useAt (N p s y z j b c u v k f l : Term n) :=
  Formula.conj (.eq (Travel.width u) (.unary .succ j))
    (.conj (.imp (nonzeroTerm l) (recordAt N p u j k f l))
      (Denials.live N s y z j b c u v f))

def ticket (N p s f x t : Term n) :=
  Formula.conj (.eq x (Mixed.payload t))
    (useAt N p s (keyDot t) (markDot t) (origin t) (keyData t) (markData t)
      (Annotation.page t) (Annotation.pivot t) (counter t) f (Annotation.left t))

def holds (N p s log f x t r w m : Term n) :=
  Formula.conj (ticket N p s f x t)
    (.conj (pointsTo log (size log) f t r)
    (.conj (.eq (sourceF r) f)
    (.conj (.eq (Annotation.frame t) w)
      (ObjectWalk.Mixed.ready s t (Env.obj w) (Env.obj w) m))))

def caller (N p s log f x t r w m g y q : Term n) :=
  Formula.conj (holds N p s log f x t r w m)
    (.conj (compatible f g) (.conj (agreement w y f g) (ObjectWalk.Joint.valid f g s m q)))


def ordinary (old : Proof Δ (Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.holds N table s log f x t r w m)) :
    Proof Δ (holds N table s log f x t r w m) := by
  have tok := Proof.conjLeft old
  have use := Proof.conjRight tok
  have rec₀ := Proof.conjLeft use
  exact .conjIntro (.conjIntro (.conjLeft tok)
    (.conjIntro (.conjLeft rec₀) (.conjIntro (.impIntro (PRA.under _ rec₀)) (.conjRight use))))
    (.conjRight old)

theorem callerZF (N p s log f x t r w m g y q : Term n) :
    caller N (Reindex.tableAt p) s log f x t r w m g y q =
      Track.caller N p s log f x t r w m g y q := rfl

end TimeTravelZF.Inaccessible.Deduction.Permanent.ByTable
