import TimeTravelZF.CertificateSessionMinimumRootOrdinary
import TimeTravelZF.CertificateSessionSiteAgreement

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
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate
open TreeScan.Travel.Inputs
open Mode.Screen (site ordinary agreement screened inspectSame ordinaryEq)
variable {Γ : List (Formula (m+1))} {D : Dynamic.Session}
variable {k : Nat} {T : Signed.Formula} {ok : T.arity ≤ m}
set_option pp.maxSteps 100
set_option maxHeartbeats 1700000

def selectedGate (M : Funded.Model) (k : Nat) :=
  site k (legacyGate M k) (Frozen.gate (Mode.Screen.ordinary k (legacyGate M k)) M.sentence)

def broadenCongr {q p : Program 1} {z : Term n} (b : Program 1)
    (e : Proof Δ (.eq (.unary q z) (.unary p z))) :
    Proof Δ (.eq (.unary (Frozen.broaden q b) z) (.unary (Frozen.broaden p b) z)) := by
  let E := Formula.eq (.unary q z) .one
  refine TreeScan.Orient.split E ?_ ?_
  · have yes : Proof (E :: Δ) E := assumeEq
    have hit := (PRA.under E e.symmEq).eqTrans yes
    exact (TreeScan.Orient.selectYes yes yes).eqTrans (TreeScan.Orient.selectYes hit hit).symmEq
  · have no : Proof (E.neg :: Δ) E.neg := .logical (.premise .zero)
    have miss : Proof (E.neg :: Δ) (Formula.eq (.unary p z) .one).neg :=
      .impIntro (.impElim (.logical (.premise (.succ .zero)))
        ((PRA.under _ (PRA.under _ e)).eqTrans assumeEq))
    exact (TreeScan.Orient.selectNo no (.refl _)).eqTrans (TreeScan.Orient.selectNo miss (.refl _)).symmEq

def sameGate (M : Funded.Model) (k : Nat) (z : Term n) :
    Proof Δ (.eq (.unary (selectedGate M k) z) (.unary (screened M k) z)) := by
  let E := Formula.eq (.unary Mode.Screen.numericalTest z) .one
  refine TreeScan.Orient.split E ?_ ?_
  · have yes : Proof (E :: Δ) E := assumeEq
    have e := broadenCongr (Frozen.boundedTest M.sentence) (ordinaryEq (Δ := E :: Δ) M k z)
    exact (TreeScan.Orient.selectYes yes e).eqTrans (TreeScan.Orient.selectYes yes (.refl _)).symmEq
  · have no : Proof (E.neg :: Δ) E.neg := .logical (.premise .zero)
    exact (TreeScan.Orient.selectNo no (.refl _)).eqTrans (TreeScan.Orient.selectNo no (.refl _)).symmEq

def selectedSites (M : Funded.Model) (k : Nat) {g : Term n}
    (h : Proof Δ (sites (Frozen.admitted M k) g)) :
    Proof Δ (sites (selectedGate M k) g) :=
  Archive.Entries.build (.impIntro ((inspectSame (sameGate M k _)).eqTrans
    (.impElim (agreement M k _).conjLeft
      (Archive.Entries.get (PRA.under _ h) (available assumeEq)))))

def screenedPremise (run reply : Program 3) (hk : D.k = k)
    (fuel : D.fuel = (Funded.model T ok).fuel k)
    (scan : D.scanner = Volume.controller k T ok)
    (gate : D.site = selectedGate (Funded.model T ok) k)
    (pr : Proof Γ (Theory.premise k m T))
    (bad : Proof Γ (NumberTerms.formula (Reflection.variables m) T).neg) :
    Proof Γ ((requirement D).subst (atPolicy k (.zero 3) T ok)) := by
  have h := enterOrdinary k run reply T ok (controllerStart k run reply T ok pr bad)
  apply transfer D k (initialPolicy (Funded.model T ok) run reply k) (.zero 3)
  exact fromOrdinary run reply hk fuel scan
    (gate ▸ selectedSites _ k (admittedSites run reply h)) h

end SeedInput
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
