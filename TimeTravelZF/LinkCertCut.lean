import TimeTravelZF.LinkCertGrow

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
variable {driver : Program 4}

def cutTree (N s g f ctx pc w xs l a refs log : Term n) :=
  let m := markIndex N s g
  let x := denial m (.unary .succ m) (Exit.branch pc w) xs
  node (header (neg f) x (token N s g pc w xs l) (ref (size log) f ctx a refs)) .zero .zero

def Supported.right (old : Supported Δ driver p i g s (cutCell f ctx l r) ctx pc w xs a book log refs kids)
    (en : Proof Δ (enabled cutRule Replace.scanner (cutCell f ctx l r) ctx)) :
    let N := (source driver).budget p
    Supported Δ driver p (.unary .succ i) (Exit.moves s g) (Exit.dst N s g) r (push (neg f) ctx)
      (.binary skipLeft pc l) w (Exit.saved N s g (Exit.branch pc w) xs)
      (push (token N s g pc w xs l) a) (Ledger.insert N s g ctx xs a book)
      (add N s g f ctx pc w xs l a refs log) (push (ref (size log) f ctx a refs) refs)
      (push (cutTree N s g f ctx pc w xs l a refs log) kids) := by
  let N := (source driver).budget p
  have data := Annotation.accept (Annotation.construct w xs (Denials.issue old.state.run.state.checked.state))
  have link := Links.issue (Δ := Δ) N s g f ctx pc w xs l a refs log
  have cert := denialLeaf data link
  have prev := drawList (index s g) .one old.certs
  exact ⟨old.state.right en,addHead (growList _ prev) cert⟩

def Supported.restrict (old : Supported Δ driver p i g s (unaryCell 1 h ctx l) ctx pc w xs a book log refs kids)
    (sub : Proof Δ (Travel.sub h ctx)) (child : Proof Δ (provesAt Replace.scanner l h)) :
    let N := (source driver).budget p
    Supported Δ driver p (.unary .succ i) (moveList g s) (board N g s) l h pc w
      (Reindex.subset ctx h xs) (Reindex.subset ctx h a) book log (Reindex.subset ctx h refs)
      (Reindex.subset ctx h kids) :=
  ⟨⟨old.state.run.keep sub,old.state.sites,child⟩,Inputs.keep (drawList (index s g) .zero old.certs) sub⟩

def Supported.extend (old : Supported Δ driver p i g s x ctx pc w xs a book log refs kids)
    (F : Formula n) : Supported (F :: Δ) driver p i g s x ctx pc w xs a book log refs kids :=
  ⟨old.state.extend F,PRA.under F old.certs⟩

def Supported.rewrite (old : Supported Δ driver p i g s x ctx pc w xs a book log refs kids)
    (e : Proof Δ (.eq x y)) : Supported Δ driver p i g s y ctx pc w xs a book log refs kids :=
  ⟨old.state.rewrite e,old.certs⟩
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
