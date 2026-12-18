import TimeTravelZF.BoundaryTableContext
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


variable {cs : Term n}

def checks (N table s log y ctx xs cs : Term n) :=
  ProofTree.Parametric.Checked.checks testAt N table s log y ctx xs cs

theorem riseTable (p : Term n) :
    rise (Reindex.tableAt p) = Reindex.tableAt (rise p) := by
  simp only [Reindex.tableAt,compiledTable,rise,Term.rename_unary]

def readZF (old : Proof Δ (ProofTree.Context.checks N p s log y ctx xs cs)) :
    Proof Δ (checks N (Reindex.tableAt p) s log y ctx xs cs) := by
  refine ProofTree.Parametric.Checked.rows (op := Track.Batch.testAt) (p := p) ?_ old
  unfold ProofTree.Parametric.Transport.Raised
  rw [riseTable]
  exact ⟨fun h => h,fun h => fromZF h⟩

def returnZF (old : Proof Δ (checks N (Reindex.tableAt p) s log y ctx xs cs)) :
    Proof Δ (ProofTree.Context.checks N p s log y ctx xs cs) := by
  refine ProofTree.Parametric.Checked.rows (nextOp := Track.Batch.testAt) (q := p) ?_ old
  unfold ProofTree.Parametric.Transport.Raised
  rw [riseTable]
  exact ⟨fun h => h,fun h => toZF h⟩

def retable (eq : Proof Δ (.eq q p)) (old : Proof Δ (checks N p s log y ctx xs cs)) :
    Proof Δ (checks N q s log y ctx xs cs) := by
  have cfg := mapTwo .pairCode (.refl N) (mapTwo .pairCode eq (.refl (pair s log)))
  have base := mapTwo .pairCode cfg (.refl y)
  exact .conjIntro (.conjLeft old) (.conjIntro (.conjLeft (.conjRight old))
    ((mapTwo (Inputs.check (Inputs.inspect (ProofTree.Parametric.Checked.test testAt)))
      (.refl _) (mapTwo .pairCode base (.refl _))).eqTrans (.conjRight (.conjRight old))))

def zeroAgreement (N p s log y ctx xs cs : Term n) :=
  let left := ProofTree.Context.checks N p s log y ctx xs cs
  let right := checks N (sourceTable 0 p) s log y ctx xs cs
  Formula.conj (.imp left right) (.imp right left)

def zeroAgreementProof (N p s log y ctx xs cs : Term n) :
    Proof Δ (zeroAgreement N p s log y ctx xs cs) :=
  .conjIntro (.impIntro (retable (zeroTable p) (readZF (.logical (.premise .zero)))))
    (.impIntro (returnZF (retable (zeroTable p).symmEq (.logical (.premise .zero)))))

def zeroAgreementInPRA : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all
      (zeroAgreement (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))) := by
  repeat apply Proof.allIntro
  exact zeroAgreementProof _ _ _ _ _ _ _ _
end TimeTravelZF.Inaccessible.Deduction.Permanent.ByTable
