import TimeTravelZF.LinkVaultBooks
import TimeTravelZF.BookAccess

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
variable {driver : Program 4}

/-- A quoted cut has separate address certificates for its children. The
physical transition is the same as for an ordinary scanner cut. -/
def State.quotedCut (old : State Δ driver p i g s (cutCell f ctx l r) ctx pc w xs a book log refs kids vault)
    (left : Proof Δ (provesAt Library.rule l (push f ctx)))
    (right : Proof Δ (provesAt Library.rule r (deniedCtx f ctx))) :
    let N := (source driver).budget p
    State Δ driver p (.unary .succ i) (Exit.moves s g) (Exit.dst N s g) r (push (neg f) ctx)
      (.binary skipLeft pc l) w (Exit.saved N s g (Exit.branch pc w) xs)
      (push (token N s g pc w xs l) a) (Ledger.insert N s g ctx xs a book)
      (add N s g f ctx pc w xs l a refs log) (push (ref (size log) f ctx a refs) refs)
      (push (cutTree N s g f ctx pc w xs l a refs log) kids) (snoc vault kids) := by
  let N := (source driver).budget p
  have run := old.live.state.run
  have data := Annotation.accept (Annotation.construct w xs (Denials.issue run.state.checked.state))
  have link := Links.issue (Δ := Δ) N s g f ctx pc w xs l a refs log
  have cert := denialLeaf data link
  have prev := drawList (index s g) .one old.live.certs
  have sites := Sites.store N s g pc w xs a refs old.live.state.sites left
  exact ⟨⟨⟨run.right,sites,right⟩,addHead (growList _ prev) cert⟩,
    store g _ _ _ _ old.saved old.live.certs⟩
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
