import TimeTravelZF.LinkVaultGuardReturn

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
namespace Frozen
open Correspondence
local notation "numeric" => Library.Partial.Walk.code
structure Guarded (Δ : List (Formula n)) (driver : Program 4)
    (p i g s x ctx pc w xs a book log refs kids vault : Term n) where
  state : State Δ driver p i g s x ctx pc w xs a book log refs kids vault
  ok : Proof Δ (live w ctx a refs)
  archive : Proof Δ (saved log)

variable {driver : Program 4}

def start (driver : Program 4) (p : Term n) (ok : Proof Δ (.eq (.unary refuteZF p) .one)) :
    let N := (source driver).budget p
    Guarded Δ driver p .zero .zero (Anchor.initial N) (Reindex.root p) .zero
      .zero Reindex.emptyFrame .zero .zero .zero .zero .zero .zero .zero :=
  ⟨Vault.start driver p ok,initial _,Entries.nil _ _⟩

def Guarded.right (old : Guarded Δ driver p i g s (cutCell f ctx l r) ctx pc w xs a book log refs kids vault)
    (en : Proof Δ (enabled cutRule Replace.scanner (cutCell f ctx l r) ctx)) :
    let N := (source driver).budget p
    Guarded Δ driver p (.unary .succ i) (Exit.moves s g) (Exit.dst N s g) r (push (neg f) ctx)
      (.binary skipLeft pc l) w (Exit.saved N s g (Exit.branch pc w) xs)
      (push (token N s g pc w xs l) a) (Ledger.insert N s g ctx xs a book)
      (add N s g f ctx pc w xs l a refs log) (push (ref (size log) f ctx a refs) refs)
      (push (cutTree N s g f ctx pc w xs l a refs log) kids) (snoc vault kids) :=
  ⟨old.state.right en,.conjLeft (cut _ _ _ _ _ _ _ old.ok old.archive),
    .conjRight (cut _ _ _ _ _ _ _ old.ok old.archive)⟩

def Guarded.restrict (old : Guarded Δ driver p i g s (unaryCell 1 h ctx l) ctx pc w xs a book log refs kids vault)
    (sub : Proof Δ (Travel.sub h ctx)) (child : Proof Δ (provesAt Library.rule l h)) :
    let N := (source driver).budget p
    Guarded Δ driver p (.unary .succ i) (moveList g s) (board N g s) l h pc w
      (Reindex.subset ctx h xs) (Reindex.subset ctx h a) book log (Reindex.subset ctx h refs)
      (Reindex.subset ctx h kids) vault :=
  ⟨old.state.restrict sub child,Frozen.restrict old.ok sub,old.archive⟩

def Guarded.quotedCut (old : Guarded Δ driver p i g s (cutCell f ctx l r) ctx pc w xs a book log refs kids vault)
    (left : Proof Δ (provesAt Library.rule l (push f ctx)))
    (right : Proof Δ (provesAt Library.rule r (deniedCtx f ctx))) :
    let N := (source driver).budget p
    Guarded Δ driver p (.unary .succ i) (Exit.moves s g) (Exit.dst N s g) r (push (neg f) ctx)
      (.binary skipLeft pc l) w (Exit.saved N s g (Exit.branch pc w) xs)
      (push (token N s g pc w xs l) a) (Ledger.insert N s g ctx xs a book)
      (add N s g f ctx pc w xs l a refs log) (push (ref (size log) f ctx a refs) refs)
      (push (cutTree N s g f ctx pc w xs l a refs log) kids) (snoc vault kids) :=
  ⟨old.state.quotedCut left right,.conjLeft (cut _ _ _ _ _ _ _ old.ok old.archive),
    .conjRight (cut _ _ _ _ _ _ _ old.ok old.archive)⟩

def Guarded.quoteNumberInstance (old : Guarded Δ driver p i g s (unaryCell 9 (pair f b) ctx l) ctx pc w xs a book log refs kids vault)
    (negative : Proof Δ (mem ctx (neg (tagTerm 11 f))))
    (pos : Proof Δ (mem ctx (Exit.premise l)))
    (same : Proof Δ (compatible (Exit.premise l) f)) :
    let t := pick ctx a (neg (tagTerm 11 f))
    let r := pick ctx refs (neg (tagTerm 11 f))
    let y := sent (origin t) (numArg w b ctx xs l)
    let c := envelope (sourceF r) y (bodyTree t r (pick ctx kids (Exit.premise l)))
    Guarded Δ driver p (.unary .succ i) (tripMoves g t) (returnsTo s t)
      (Annotation.left t) (push (sourceF r) (context r)) (.unary .succ (counter t))
      (Exit.branch (counter t) (Annotation.frame t)) (push y (Annotation.deps t))
      (push (note c) (notes r)) book log (push (pointer c) (children r))
      (push c (Env.get vault (number r))) vault := by
  have hit := Links.choose old.state.live.state.run.active negative
  exact ⟨(old.state.quoteNumberInstance negative pos same).2.2,
    received old.archive hit _,old.archive⟩
end Frozen
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
