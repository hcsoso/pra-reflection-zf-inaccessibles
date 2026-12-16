import TimeTravelZF.LinkVaultDynamicKeep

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
def atomMark (j : Nat) : Term n := node (tagTerm j .zero) .zero .zero

def markAtom {j : Nat} (lt : j < 5) (tag : Proof Δ (.eq (hd f) (.numeral j))) (x : Term n) :
    Proof Δ (Shadow.valid (tagTerm j .zero) (atomTree f x) (atomMark j)) := by
  have no (i : Nat) (ne : j ≠ i) {R : Formula n} :
      Proof Δ (.imp (.eq (hd (tagTerm j (.zero : Term n))) (.numeral i)) R) :=
    .impIntro (.absurd (.impElim (Anchor.distinct j i ne) ((headEq _ _).symmEq.eqTrans assumeEq)))
  exact Shadow.make (.conjIntro (tag.eqTrans (headEq _ _).symmEq)
    (.conjIntro (.conjIntro (no 6 (by omega)) (no 7 (by omega)))
      (.conjIntro (no 8 (by omega)) (.conjIntro (no 9 (by omega))
        (.conjIntro (no 10 (by omega)) (no 11 (by omega)))))))

def lowCode (j : Nat) (lt : j < 5) (w a : Term n) :
    Proof Δ (.eq (numeric w (tagTerm j a)) (tagTerm j .zero)) :=
  (Library.Partial.Walk.start true _ _).eqTrans (Library.Partial.Walk.atom true j lt _ _ _)

def bankMark : Term n := node Fresh.banks (atomMark 4) .zero

def bankStep (old : Shadow.Tracked Δ driver p i g s (Funding.terminal 21 .zero ctx) ctx pc w xs a book log refs kids vault zs shelf)
    (negative : Proof Δ (mem ctx (neg Fresh.banks))) :
    let N := (source driver).budget p
    let t := pick ctx a (neg Fresh.banks)
    let r := pick ctx refs (neg Fresh.banks)
    let c := bankTree r (Birth.count s) (origin t)
    Shadow.Tracked Δ driver p (.unary .succ i) (tripMoves (Multi.bankMoves s g) t)
      (returnsTo (Multi.bankBoard N s g) t)
      (Annotation.left t) (push (sourceF r) (context r)) (.unary .succ (counter t))
      (Exit.branch (counter t) (Annotation.frame t))
      (shifted (Multi.bankArg (Birth.count s)) (origin t) (Annotation.deps t))
      (push (note c) (notes r)) book log (push (pointer c) (children r))
      (push c (Env.get vault (Links.number r))) vault (push bankMark (Env.get shelf (Links.number r))) shelf := by

  let t := pick ctx a (neg Fresh.banks)
  let r := pick ctx refs (neg Fresh.banks)
  have base := old.current.guarded
  have back := Frozen.access base.ok base.archive base.state.live.state.run.active negative
  have hit := Proof.conjLeft back
  have same := Proof.conjRight (Proof.conjRight hit)
  have tag := (Proof.conjLeft (weak same)).symmEq.eqTrans (headEq _ _)
  have child := Signature.unbind (Links.join same (formulaEq (receiverShape hit)))
  have inner := (Proof.conjLeft (weak child)).symmEq.eqTrans (headEq _ _)
  have label := (object (Δ := Δ) true Fresh.bank (Env.nums w)).eqTrans
    (mapTwo .nodeCode (.refl _) (lowCode 4 (by decide) w .zero))
  have data := markAtom (j := 4) (by decide) inner (Multi.bankValue (Birth.count s) (.unary .succ (origin t)))
  have sealedHead := Shadow.objectSeal (x := sent (origin t) (Multi.bankArg (Birth.count s))) tag data
  have eq := label.symmEq.eqTrans (Proof.conjRight (Proof.conjRight back))
  exact ⟨⟨⟨base.state.bank negative, Frozen.insert (j := 10) (by decide) (by decide)
    tag (.conjLeft (.conjRight back)) _ _, base.archive⟩,
    Shadow.add (Storage.fetch old.history hit) (Shadow.change eq sealedHead)⟩,old.history⟩

def Dispatch.applyBank (old : Shadow.Tracked Δ driver p i g s x ctx pc w xs a book log refs kids vault zs shelf)
    (step : Dispatch.Next Δ driver p i R) :
    Proof Δ (.imp (enabled Fresh.leafRule Replace.scanner x ctx) R) := by
  let F := enabled Fresh.leafRule Replace.scanner x ctx
  have info := bankFacts (branchAssumption (Δ := Δ) F)
  exact .impIntro (step (bankStep (Dispatch.cell (Dispatch.weaken old F) (.conjLeft info)) (.conjRight info)))
end Dynamic
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
