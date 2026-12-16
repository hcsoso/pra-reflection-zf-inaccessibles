import TimeTravelZF.LinkVaultStore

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
structure State (Δ : List (Formula n)) (driver : Program 4)
    (p i g s x ctx pc w xs a book log refs kids vault : Term n) where
  live : Supported Δ driver p i g s x ctx pc w xs a book log refs kids
  saved : Proof Δ (valid ((source driver).budget p) p s log vault)

variable {driver : Program 4}

def start (driver : Program 4) (p : Term n) (ok : Proof Δ (.eq (.unary refuteZF p) .one)) :
    let N := (source driver).budget p
    State Δ driver p .zero .zero (Anchor.initial N) (Reindex.root p) .zero
      .zero Reindex.emptyFrame .zero .zero .zero .zero .zero .zero .zero :=
  ⟨Supported.start driver p ok,empty _ _ _⟩

def State.right (old : State Δ driver p i g s (cutCell f ctx l r) ctx pc w xs a book log refs kids vault)
    (en : Proof Δ (enabled cutRule Replace.scanner (cutCell f ctx l r) ctx)) :
    let N := (source driver).budget p
    State Δ driver p (.unary .succ i) (Exit.moves s g) (Exit.dst N s g) r (push (neg f) ctx)
      (.binary skipLeft pc l) w (Exit.saved N s g (Exit.branch pc w) xs)
      (push (token N s g pc w xs l) a) (Ledger.insert N s g ctx xs a book)
      (add N s g f ctx pc w xs l a refs log) (push (ref (size log) f ctx a refs) refs)
      (push (cutTree N s g f ctx pc w xs l a refs log) kids) (snoc vault kids) :=
  ⟨old.live.right en,store g _ _ _ _ old.saved old.live.certs⟩

def State.restrict (old : State Δ driver p i g s (unaryCell 1 h ctx l) ctx pc w xs a book log refs kids vault)
    (sub : Proof Δ (Travel.sub h ctx)) (child : Proof Δ (provesAt Replace.scanner l h)) :
    let N := (source driver).budget p
    State Δ driver p (.unary .succ i) (moveList g s) (board N g s) l h pc w
      (Reindex.subset ctx h xs) (Reindex.subset ctx h a) book log (Reindex.subset ctx h refs)
      (Reindex.subset ctx h kids) vault :=
  ⟨old.live.restrict sub child,draw (index s g) .one old.saved⟩

def State.unpack (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault)
    (en : Proof Δ (enabled unpackRule Replace.scanner x ctx)) :
    let d := argument x
    let c := pick ctx kids (tagTerm 9 d)
    State Δ driver p (.unary .succ i) (moveList g s) (board ((source driver).budget p) g s)
      (lhs x) (push (fst d) (push (snd d) ctx)) pc w (projected ctx xs d)
      (annotations c a) book log (pointers c refs) (trees c kids) vault :=
  ⟨old.live.unpack en,draw (index s g) .one old.saved⟩

def State.extend (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault)
    (F : Formula n) : State (F :: Δ) driver p i g s x ctx pc w xs a book log refs kids vault :=
  ⟨old.live.extend F,PRA.under F old.saved⟩

def State.rewrite (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault)
    (e : Proof Δ (.eq x y)) : State Δ driver p i g s y ctx pc w xs a book log refs kids vault :=
  ⟨old.live.rewrite e,old.saved⟩
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
