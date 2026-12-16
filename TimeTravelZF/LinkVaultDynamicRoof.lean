import TimeTravelZF.LinkVaultDynamicBank

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Vault
variable {vault ident : Term n}
namespace Dynamic
open Library.Partial.Walk
variable {src : Bool} {R : Formula n}
open Frozen Frozen.Shadow Correspondence
variable {zs shelf : Term n} {driver : Program 4}
local notation "numeric" => Library.Partial.Walk.code
def roofMark (w a b : Term n) :=
  pairLabel w (tagTerm 3 .zero) (joinF (Multi.path a) (Multi.path b)) (atomMark 3)
    (pairLabel w (Multi.path a) (Multi.path b) (atomMark 2) (atomMark 2))

def markLow (j : Nat) (lt : j < 5) (w a x : Term n) :
    Proof Δ (Shadow.valid (numeric w (tagTerm j a)) (atomTree (tagTerm j a) x) (atomMark j)) :=
  Shadow.change (lowCode j lt w a).symmEq (markAtom lt (headEq _ _) x)

def markRoof (w a b m j : Term n) :
    Proof Δ (Shadow.valid (numeric w (roofBody a b)) (roofProof a b m j) (roofMark w a b)) :=
  Dynamic.combine (sent j (roofArg m)) (sent j (evidencePair pathArg pathArg))
    (markLow 3 (by decide) w .zero _)
    (Dynamic.combine (sent j pathArg) (sent j pathArg)
      (markLow 2 (by decide) w (pair (plus a .one) .zero) _)
      (markLow 2 (by decide) w (pair (plus b .one) .zero) _))

def common (old : Shadow.Tracked Δ driver p i g s (Funding.terminal 17 (pair b d) ctx) ctx pc w xs a book log refs kids vault zs shelf)
    (negative : Proof Δ (mem ctx (neg (Multi.commonTarget b d)))) :
    let N := (source driver).budget p
    let t := pick ctx a (neg (Multi.commonTarget b d))
    let r := pick ctx refs (neg (Multi.commonTarget b d))
    let c := roofTree r b d (Birth.count s) (origin t)
    Shadow.Tracked Δ driver p (.unary .succ i) (tripMoves (moveList g s) t) (returnsTo (board N g s) t)
      (Annotation.left t) (push (sourceF r) (context r)) (.unary .succ (counter t))
      (Exit.branch (counter t) (Annotation.frame t))
      (shifted (Multi.commonArg (Birth.count s)) (origin t) (Annotation.deps t))
      (push (note c) (notes r)) book log (push (pointer c) (children r))
      (push c (Env.get vault (Links.number r))) vault
      (push (node (tagTerm 10 (numeric w (roofBody b d))) (roofMark w b d) .zero)
        (Env.get shelf (Links.number r))) shelf := by

  let t := pick ctx a (neg (Multi.commonTarget b d))
  let r := pick ctx refs (neg (Multi.commonTarget b d))
  let m := Birth.count s
  let j := origin t
  have base := old.current.guarded
  have back := Frozen.access base.ok base.archive base.state.live.state.run.active negative
  have hit := Proof.conjLeft back
  have same := Proof.conjRight (Proof.conjRight hit)
  have tag := (Proof.conjLeft (weak same)).symmEq.eqTrans (headEq _ _)
  have child := Signature.unbind (Links.join same (formulaEq (receiverShape hit)))
  have data := Route.retype (certifyRoofBody .zero .zero b d m j) child (markRoof w b d m j)
  have sealedHead := Shadow.objectSeal (x := sent j (Multi.commonArg m)) tag data
  have eq := (object true (roofBody b d) (Env.nums w)).symmEq.eqTrans (Proof.conjRight (Proof.conjRight back))
  exact ⟨⟨⟨base.state.common negative, Frozen.insert (j := 10) (by decide) (by decide)
    tag (.conjLeft (.conjRight back)) _ _, base.archive⟩,
    Shadow.add (Storage.fetch old.history hit) (Shadow.change eq sealedHead)⟩,old.history⟩

def Dispatch.applyCommon (old : Shadow.Tracked Δ driver p i g s x ctx pc w xs a book log refs kids vault zs shelf)
    (step : Dispatch.Next Δ driver p i R) :
    Proof Δ (.imp (enabled (Separate.Leaf.rule 17 Separate.Leaf.roofKeys) Replace.scanner x ctx) R) := by
  let F := enabled (Separate.Leaf.rule 17 Separate.Leaf.roofKeys) Replace.scanner x ctx
  have info := roofFacts (branchAssumption (Δ := Δ) F)
  exact .impIntro (step (Dynamic.common (Dispatch.cell (Dispatch.weaken old F) (.conjLeft info)) (.conjRight info)))
end Dynamic
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
