import TimeTravelZF.LinkVaultState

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

def firstRow {q : Program 2} (h : Proof Δ (aligned q s (push f ctx) (push x xs) (push t a))) :
    Proof Δ (row q s f x t) :=
  Inputs.change (Env.first _ _) (Env.first _ _) (Env.first _ _)
    (atRow h (Grid.inside (lookupFirst _ _)))

/-- A return has already recovered all old inputs. Only the freshly
supplied argument still needs a certificate. -/
structure Returned (Δ : List (Formula n)) (driver : Program 4)
    (p i g s x f ctx pc w y xs t a book log r refs kids vault : Term n) where
  state : Verified Δ driver p i g s x (push f ctx) pc w (push y xs) (push t a)
    book log (push r refs)
  tail : Proof Δ (covers (world ((source driver).budget p) p s) (scope log) ctx xs kids)
  saved : Proof Δ (valid ((source driver).budget p) p s log vault)

def Returned.finish (old : Returned Δ driver p i g s x f ctx pc w y xs t a book log r refs kids vault)
    (head : Proof Δ (Cert.valid (world ((source driver).budget p) p s) (scope log) f y c)) :
    State Δ driver p i g s x (push f ctx) pc w (push y xs) (push t a)
      book log (push r refs) (push c kids) vault :=
  ⟨⟨old.state,addHead old.tail head⟩,old.saved⟩

def Returned.finishLeaf (old : Returned Δ driver p i g s x f ctx pc w y xs t a book log r refs kids vault)
    (ne : Proof Δ (Formula.eq (hd f) (.numeral 9)).neg) :
    State Δ driver p i g s x (push f ctx) pc w (push y xs) (push t a)
      book log (push r refs) (push (node (header f y t r) .zero .zero) kids) vault :=
  old.finish (Cert.leaf (firstRow old.state.run.state.checked.inputs) (firstRow old.state.run.active) ne)

def State.resume (old : State Δ driver p i g s (clashAddr f ctx) ctx pc w xs a book log refs kids vault)
    (en : Proof Δ (enabled clashRule Replace.scanner (clashAddr f ctx) ctx)) :
    let t := pick ctx a (neg f)
    let r := pick ctx refs (neg f)
    let j := origin t
    Returned Δ driver p (.unary .succ i)
      (push (Travel.move (keyDot t) (markDot t) (keyDot t) (markDot t) j) g)
      (result s (keyData t) (markData t) (Annotation.page t) (Annotation.pivot t) j (markDot t))
      (Annotation.left t) (sourceF r) (context r) (.unary .succ (counter t))
      (Exit.branch (counter t) (Annotation.frame t))
      (.binary sendCode (pick ctx xs f) (.unary .succ j)) (Annotation.deps t)
      (moved (keyData t) (Annotation.page t) (pick ctx a f)) (notes r)
      book log (pick ctx refs f) (children r) (Env.get vault (number r)) vault := by
  have hit := Links.choose old.live.state.run.active (Proof.conjLeft (both en))
  exact ⟨old.live.state.clash en,fetch old.saved hit,trip _ _ _ _ _ _ old.saved⟩

def sourceNotPair (old : State Δ driver p i g s (clashAddr f ctx) ctx pc w xs a book log refs kids vault)
    (en : Proof Δ (enabled clashRule Replace.scanner (clashAddr f ctx) ctx))
    (ne : Proof Δ (Formula.eq (hd f) (.numeral 9)).neg) :
    Proof Δ (Formula.eq (hd (sourceF (pick ctx refs (neg f)))) (.numeral 9)).neg := by
  have hit := Links.choose old.live.state.run.active (Proof.conjLeft (both en))
  have eq := Proof.conjLeft (weak (Proof.conjRight (Proof.conjRight hit)))
  exact .impIntro (.impElim (PRA.under _ ne) ((PRA.under _ eq).eqTrans assumeEq))
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
