import TimeTravelZF.BoundaryTableLeaf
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

open Track.Batch (Directed baseAt)
variable {cs dst nextLog : Term n}

def keepCaller (live : Inputs.Archive.Link N s b)
    (D : Directed s b) (E : Directed (rise s) (rise b))
    (old : Proof Δ (caller N p s log f x t r w m g y q)) :
    Proof Δ (caller N p b log f x t r w m g y q) := by
  have data := Proof.conjLeft old
  have tok := Proof.conjLeft data
  have val := Proof.conjRight tok
  have saved := Proof.conjRight data
  have src := Proof.conjRight saved
  have frame := Proof.conjRight src
  have ticket₁ : Proof Δ (ticket N p b f x t) :=
    .conjIntro (.conjLeft tok) (.conjIntro (.conjLeft val)
      (.conjIntro (.conjLeft (.conjRight val)) (live (.conjRight (.conjRight val)))))
  have rest := Proof.conjRight old
  have obj := Proof.conjRight (Proof.conjRight rest)
  exact .conjIntro (.conjIntro ticket₁ (.conjIntro (.conjLeft saved)
    (.conjIntro (.conjLeft src) (.conjIntro (.conjLeft frame) (D.ready (.conjRight frame))))))
    (.conjIntro (.conjLeft rest) (.conjIntro (.conjLeft (.conjRight rest))
      (.conjIntro (ObjectWalk.Joint.preserve E.symmetric (.conjLeft obj)) (.conjRight obj))))

def keep (live : Inputs.Archive.Link (rise N) (rise s) (rise dst))
    (D : Directed (rise s) (rise dst)) (E : Directed (rise (rise s)) (rise (rise dst)))
    (old : Proof Δ (checks N p s log y ctx xs cs)) :
    Proof Δ (checks N p dst log y ctx xs cs) := by
  refine ProofTree.Parametric.Checked.rows ?_ old
  refine ⟨fun h => D.symmetric.edge h,?_⟩
  intro Γ Y F X Z row
  exact give (.impIntro (keepCaller live D E (.impElim (PRA.under _ (take row)) assumeEq)))

def appendCaller (a : Term n) (old : Proof Δ (caller N p s log f x t r w m g y q)) :
    Proof Δ (caller N p s (Travel.snoc log a) f x t r w m g y q) := by
  have data := Proof.conjLeft old
  exact .conjIntro (.conjIntro (.conjLeft data)
    (.conjIntro (Mixed.laterHit a (.conjLeft (.conjRight data))) (.conjRight (.conjRight data))))
    (.conjRight old)

def append (a : Term n) (old : Proof Δ (checks N p s log y ctx xs cs)) :
    Proof Δ (checks N p s (Travel.snoc log a) y ctx xs cs) := by
  refine ProofTree.Parametric.Checked.rows ?_ old
  unfold ProofTree.Parametric.Transport.Raised
  have e : rise (Travel.snoc log a) = Travel.snoc (rise log) (rise a) := by
    simp only [Travel.snoc,TreeScan.push,rise,Term.rename_binary,Term.rename_zero]
  rw [e]
  refine ⟨fun h => h,?_⟩
  intro Γ Y F X Z row
  exact give (.impIntro (appendCaller _ (.impElim (PRA.under _ (take row)) assumeEq)))
end TimeTravelZF.Inaccessible.Deduction.Permanent.ByTable
