import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackQuotedLeaves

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

open Seal.Back (replayGate)
open Seal.Back.Uniform (Candidates Outputs emitRun emitReturn accepts)


namespace Seal.Back.Uniform
variable {tape : Term n}

def excludeOutputs (sound : Proof Δ (Truth.checked w ctx xs cs))
    (more : SiteOutputs driver Δ p i x ctx w Depth.deferredLeaf) :
    SiteOutputs driver Δ p i x ctx w Depth.pending := by
  rintro j path lt ⟨t,o,m,Γ⟩ h valid leaf
  cases t
  case nonzero a e =>
    let test := Formula.conj (.conj (.eq x (Library.address (j,path)))
      (Internal.lower (size (Env.obj w)) (.numeral o))) (.eq (TreeScan.ctx x) ctx)
    have u := branchAssumption (Δ := Δ) test
    have same := (Library.Encode.context (Δ := test :: Δ) h).symmEq.eqTrans
      ((ctxMap (Proof.conjLeft (Proof.conjLeft u))).symmEq.eqTrans (Proof.conjRight u))
    exact Candidates.close (.impIntro (Library.Eval.impossible (Truth.equations (PRA.under test sound) same)
      (t := a) (e := e) (o := o) (m := m) valid.2))
  all_goals first | exact more j path lt _ h valid trivial | exact False.elim leaf

def bookOutputs (old : Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (clr : Proof Δ (Clear.state s log))
    (joint : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs)) :
    AllSites driver Δ p i x ctx w := by
  have ar := Deep.current old.data (Joint.sound (.conjLeft (.conjLeft (.conjLeft joint))))
  have saved := Proof.conjRight clr
  have least := Minimum.Build.quotedOutputs clr old joint
  have reg := Regular.regularCasesOutputs clr old joint least
  have sets := Full.setCasesOutputs saved old joint reg
  have arithmetic := Full.calcCasesOutputs saved old joint (excludeOutputs ar sets)
  have supply := Full.supplyCasesOutputs saved old joint arithmetic
  have rows := Full.rowCasesOutputs saved old joint supply
  have draw := Full.drawCasesOutputs saved old joint rows
  exact Full.logicalOutputs clr old joint (Full.graphCasesOutputs saved old joint draw)

/-- The list of sites is the one used by the checked dispatcher.
It includes the path as well as the book number. -/
def atAddress (book : AllSites driver Δ p i x ctx w) (k : Library.Key) (mem : k ∈ Library.catalogue) :
    Candidates (accepts driver p i) Δ (fun R => .imp (Depth.branch x ctx w k) R) := by
  rcases k with ⟨j,path⟩
  have good := Library.readValid mem
  exact book j path ((Library.listed j path).mp mem).1 _ good.1 good.2

def runOutputs (old : Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (clr : Proof Δ (Clear.state s log))
    (joint : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs)) :
    Outputs Δ driver p i := by
  let normal := Ordinary.legacyOutputs old clr joint
  let book := bookOutputs old clr joint
  let L := Library.catalogue.attach.flatMap fun k => (atAddress book k.val k.property).terms
  refine ⟨normal.terms ++ L,?_⟩
  intro R use
  refine Depth.dispatch old.code (normal.run (fun m => use (List.mem_append_left _ m))) ?_
  intro k mem
  exact (atAddress book k mem).run (fun m => use
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨k,mem⟩,List.mem_attach _ _,m⟩)))

def actions (driver : Program 4) : Actions driver where
  run := runOutputs
  special := specialOutputs

end Seal.Back.Uniform

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
