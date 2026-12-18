import TimeTravelZF.BoundaryTableWait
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

def suffixCaller (a : Term n) (old : Proof Δ (caller N p s log f x t r w m g y q)) :
    Proof Δ (caller N p s (Travel.cat log a) f x t r w m g y q) := by
  have data := Proof.conjLeft old
  have idx := Proof.conjRight (Proof.conjLeft (Proof.conjRight data))
  have hit := Travel.Birth.old a (Proof.conjLeft idx)
  exact .conjIntro (.conjIntro (.conjLeft data)
    (.conjIntro (.conjIntro (Grid.inside hit) (.conjIntro hit (.conjRight idx)))
      (.conjRight (.conjRight data)))) (.conjRight old)

def suffixRows (a : Term n) (old : Proof Δ (checks N p s log y ctx xs cs)) :
    Proof Δ (checks N p s (Travel.cat log a) y ctx xs cs) := by
  refine ProofTree.Parametric.Checked.rows ?_ old
  unfold ProofTree.Parametric.Transport.Raised
  have e : rise (Travel.cat log a) = Travel.cat (rise log) (rise a) := by
    simp only [Travel.cat,rise,Term.rename_binary]
  rw [e]
  refine ⟨fun h => h,?_⟩
  intro Γ Y F X Z row
  exact give (.impIntro (suffixCaller _ (.impElim (PRA.under _ (take row)) assumeEq)))

def changeLog (e : Proof Δ (.eq h log)) (old : Proof Δ (checks N p s log y ctx xs cs)) :
    Proof Δ (checks N p s h y ctx xs cs) := by
  have cfg := mapTwo .pairCode (.refl N) (mapTwo .pairCode (.refl p) (mapTwo .pairCode (.refl s) e))
  have base := mapTwo .pairCode cfg (.refl y)
  exact .conjIntro (.conjLeft old) (.conjIntro (.conjLeft (.conjRight old))
    ((mapTwo (Inputs.check (Inputs.inspect (ProofTree.Parametric.Checked.test testAt)))
      (.refl _) (mapTwo .pairCode base (.refl _))).eqTrans (.conjRight (.conjRight old))))

def reframe (e : Proof Δ (ProofTree.Context.equalEnv w y))
    (old : Proof Δ (checks N p s log y ctx xs cs)) :
    Proof Δ (checks N p s log w ctx xs cs) := by
  refine Inputs.build (.conjLeft old) (.conjLeft (.conjRight old)) (.impIntro ?_)
  refine ProofTree.Parametric.Checked.give (.conjIntro ?_ (.conjIntro ?_ ?_))
  · exact .conjLeft (ProofTree.Parametric.Checked.take (Inputs.atRow (PRA.under _ old) assumeEq))
  · exact (PRA.under _ (Proof.conjLeft e)).eqTrans (.conjLeft (.conjRight
      (ProofTree.Parametric.Checked.take (Inputs.atRow (PRA.under _ old) assumeEq))))
  · exact (PRA.under _ (Proof.conjRight e)).eqTrans (.conjRight (.conjRight
      (ProofTree.Parametric.Checked.take (Inputs.atRow (PRA.under _ old) assumeEq))))
end TimeTravelZF.Inaccessible.Deduction.Permanent.ByTable
