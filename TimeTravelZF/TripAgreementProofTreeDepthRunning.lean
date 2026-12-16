import TimeTravelZF.TripAgreementProofTreeDepthOrigins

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
open Exit Annotation Track.Batch
variable {driver : Program 4} {gate : Program 1}

structure Running (Δ : List (Formula n)) (driver : Program 4) (gate : Program 1)
    (p i g s x ctx pc w xs log stack trees ann refs ms cs : Term n) where
  run : Funding.Ready Δ driver p i g s x pc w xs
  code : Proof Δ (ready x ctx w)
  sites : Proof Δ (Depth.sites gate log)
  past : Proof Δ (origins log)
  data : Proof Δ (Store.state ((source driver).budget p) p s log stack trees w ctx xs ann refs ms cs)
  live : Proof Δ (Store.live s w)
  early : Proof Δ (Env.live (count s) (Env.obj w))

def Running.change (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (e : Proof Δ (.eq x y)) :
    Running Δ driver gate p i g s y ctx pc w xs log stack trees ann refs ms cs :=
  ⟨old.run.change e, Depth.change e (.refl _) (.refl _) old.code, old.sites, old.past, old.data,
    old.live, old.early⟩

def Running.keep (old : Running Δ driver gate p i g s (unaryCell 1 h ctx l) ctx pc w xs
    log stack trees ann refs ms cs) (sub : Proof Δ (Travel.sub h ctx))
    (child : Proof Δ (ready l h w)) :
    let N := (source driver).budget p
    Running Δ driver gate p (.unary .succ i) (moveList g s) (Reindex.board N g s)
      l h pc w (Reindex.subset ctx h xs) log stack trees (Reindex.subset ctx h ann)
      (Reindex.subset ctx h refs) (Reindex.subset ctx h ms) (Reindex.subset ctx h cs) :=
  ⟨old.run.keep, child, old.sites, old.past, Store.advance (index s g) .zero (Store.atRestriction old.data sub),
    Store.liveDraw _ (index s g) .one old.live, outputBase _ (index s g) .one old.early⟩

def Running.right (old : Running Δ driver gate p i g s (cutCell f ctx l r) ctx pc w xs
    log stack trees ann refs ms cs) (left : Proof Δ (ready l (push f ctx) w))
    (right : Proof Δ (ready r (push (neg f) ctx) w))
    (obj : Proof Δ (ObjectWalk.Joint.valid f f (Exit.dst ((source driver).budget p) s g)
      (Env.obj w) (Env.obj w))) :
    let N := (source driver).budget p
    let t := token N s g pc w xs l
    let ref := Links.ref (size log) f ctx ann refs
    let next := Links.add N s g f ctx pc w xs l ann refs log
    let m := markIndex N s g
    let x := Travel.denial m (.unary .succ m) (Exit.branch pc w) xs
    let z := packet t ref (Env.obj w)
    Running Δ driver gate p (.unary .succ i) (Exit.moves s g) (Exit.dst N s g)
      r (push (neg f) ctx) (.binary skipLeft pc l) w (Exit.saved N s g (Exit.branch pc w) xs)
      next (snoc stack ms) (snoc trees cs) (push t ann) (push ref refs)
      (push z ms) (push (node (header (neg f) x w z) .zero .zero) cs) :=
  ⟨old.run.right, right, Depth.cut _ s g pc xs ann refs old.sites left,
    originsCut _ s g pc xs ann refs old.past old.early left,
    Store.atComparedCut old.run (forget left) old.early obj old.data,
    Store.liveDraw _ (index s g) (.numeral 2) old.live,
    outputBase _ (index s g) (.numeral 2) old.early⟩
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
