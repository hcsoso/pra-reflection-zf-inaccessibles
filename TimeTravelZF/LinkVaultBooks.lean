import TimeTravelZF.LinkVaultPaths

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
variable {driver : Program 4} {R : Formula n}
variable (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault)
  (step : Next Δ driver p i R)
include old step

/-- A closed wrapper tests membership of its single hypothesis. Its
actual child is the lowered quotation, at the empty path of this entry. -/
def applyClosed {A : F} (d : Source.Closed A) (j : Nat) (lt : j < 13)
    (same : Library.book j = Library.closed d) :
    Proof Δ (.imp (enabled (ClosedUse.rule d) Replace.scanner x ctx) R) := by
  let test := enabled (ClosedUse.rule d) Replace.scanner x ctx
  have parts := ClosedUse.elim d (branchAssumption (Δ := Δ) test)
  have state := (old.extend test).rewrite (Proof.conjLeft parts)
  have sub := subCons (memberBridge (Proof.conjRight parts)) (subNil ctx)
  exact .impIntro (step (state.restrict sub (Library.closedRoot d j lt same)))

/-- A saved replacement proof carries an ordered context of obligations.
The wrapper has already checked each of these against the current context. -/
def applySaved (w : Replace.Saved) (j : Nat) (lt : j < 13)
    (same : Library.book j = Library.saved w) :
    Proof Δ (.imp (enabled w.gateP Replace.scanner x ctx) R) := by
  let test := enabled w.gateP Replace.scanner x ctx
  have parts := w.elim (branchAssumption (Δ := Δ) test)
  have state := (old.extend test).rewrite (Proof.conjLeft parts)
  have sub := subsetBridge w.gamma.length (Proof.conjRight parts)
  exact .impIntro (step (state.restrict sub (Library.savedRoot w j lt same)))
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
