import TimeTravelZF.CertificateSessionMinimumRootRequirement

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program Stopping PRLogic PRA Scan Assembly Coding
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate.Command
open Launch.BankSeed.Numerals.Batch
open Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller
open Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth
open Pattern (Slots Matches eval up)
open Template.Standard (Admissible)
open ClaimCode.Path.ArithmeticRead (direct directValid)
variable {n m r : Nat} {Δ : List (Formula n)}
set_option maxRecDepth 9000
set_option maxHeartbeats 750000
namespace SeedInput

open Inaccessible Transfer Restart.Cutoff.Guarded
open Loaded.ArithmeticSeed (ordinaryStart initialPolicy baseAt controllerStart enterOrdinary)
open Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest (sites)
variable {Γ : List (Formula (m+1))} {D : Dynamic.Session}
variable {k : Nat} {T : Signed.Formula} {ok : T.arity ≤ m}
set_option pp.maxSteps 100
set_option maxHeartbeats 1700000

def fromOrdinary (run reply : Program 3) (hk : D.k = k)
    (fuel : D.fuel = (Funded.model T ok).fuel k)
    (scan : D.scanner = Volume.controller k T ok)
    (old : Proof Γ (sites D.site (baseAt k T ok).log))
    (h : Proof Γ (ordinaryStart k run reply T ok)) :
    Proof Γ (starting D k (initialPolicy (Funded.model T ok) run reply k) T ok) := by
  have a := h.conjRight
  have b := a.conjRight.conjRight
  have c := b.conjRight.conjRight.conjRight
  unfold starting Dynamic.Session.Seed.ordinary
  rw [hk, fuel, scan]
  exact .conjIntro (.conjIntro a.conjLeft b.conjLeft.conjLeft)
    (.conjIntro b.conjLeft.conjRight (.conjIntro old c))

def admittedSites (run reply : Program 3) (h : Proof Γ (ordinaryStart k run reply T ok)) :
    Proof Γ (sites (Frozen.admitted (Funded.model T ok) k) (baseAt k T ok).log) := by
  have a := h.conjRight.conjRight.conjRight.conjRight
  exact Frozen.start a.conjLeft a.conjRight.conjLeft

def fromPremise (run reply : Program 3) (hk : D.k = k)
    (fuel : D.fuel = (Funded.model T ok).fuel k)
    (scan : D.scanner = Volume.controller k T ok)
    (site : D.site = Frozen.admitted (Funded.model T ok) k)
    (pr : Proof Γ (Theory.premise k m T))
    (bad : Proof Γ (NumberTerms.formula (Reflection.variables m) T).neg) :
    Proof Γ ((requirement D).subst (atPolicy k (.zero 3) T ok)) := by
  have h := enterOrdinary k run reply T ok (controllerStart k run reply T ok pr bad)
  apply transfer D k (initialPolicy (Funded.model T ok) run reply k) (.zero 3)
  exact fromOrdinary run reply hk fuel scan (site ▸ admittedSites run reply h) h

end SeedInput
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
