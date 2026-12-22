import TimeTravelZF.CertificateSessionMinimumSeedSelectionClose
import TimeTravelZF.CertificateSessionMinimumSeedFallback
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.MinimumBody.Opaque (Codes)
open Uniform (hypotheses width)
open Uniform.Fields
open Admission.Verify.Issue.Journal.Return.Blueprint
open AnswerCode.Route.Service.Site
open AnswerCode.Route.Service.Site.Trip.Issued
open Template (Ambient)
open Template.Standard (Admissible)
open Pattern (Slots extend)
set_option maxHeartbeats 800000
set_option maxRecDepth 8000
set_option pp.maxSteps 70


open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session
open Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded Dynamic
open Uniform.Fields.Searches (Installed data)
variable (k : Nat) (C : Codes) (P : Slot.Ports) (z : Uniform.Fields) (scan : Term 2 → Term 2)
variable (rest back : Program 3) (orig : Term 29)


open Inaccessible.Induction (language)

variable (R : Program 2) (F : OpenData 33) (raw : Term 2)


namespace Physical


namespace Setup
variable (b : Setup) (a : SeedArgs) (σ : Slots 2 29) (seed : Term 2 → Term 2)
variable (v : Admissible hypotheses σ Uniform.width)
variable (H : OpenData 33)


open AddressCode (ctxCode)
variable (L : Aux.Ctx) (V : OpenData 33)

def testedPrefix (U : OpenData 33) (xs : Term 2) :=
  Selection.prefixOf (Candidate.check b.scheme b.restart) (Pack.program b.k b.C U.build)
    (.numeral (ctxCode L)) xs input

def twice := b.testedPrefix L V (b.testedPrefix L H b.raw)
def entire := TreeScan.Travel.cat (b.twice H L V) (.numeral (ctxCode L))

def RowsAt (U : OpenData 33) (xs : Term 2) :=
  (Candidate.install b.scheme b.restart).Templates →
    Selection.Row b.scheme (Pack.program b.k b.C U.build) input hypotheses xs

def seedRows (fixed : b.FixedRows L) : b.RowsAt H (b.entire H L V) :=
  fun T => Selection.retained b.scheme (Candidate.check b.scheme b.restart)
    (Pack.program b.k b.C V.build) (.numeral (ctxCode L)) b.raw input
    (Pack.program b.k b.C H.build) T (fixed H.build)

def returnRows (fixed : b.FixedRows L) : b.RowsAt V (b.entire H L V) :=
  fun T => Selection.generate b.scheme (Candidate.check b.scheme b.restart)
    (Pack.program b.k b.C V.build) (.numeral (ctxCode L)) (b.testedPrefix L H b.raw) input
    T (fixed V.build)

def proveRows (T : Term 2 → Slot.Launch.Symbols)
    (h : SeedTemplate b.k b.C b.ports b.z (fun xs => (T xs).scan) b.rest b.back H a σ v)
    (xs : Term 2) (accepted : b.RowsAt H xs) :
    b.z.seedMinimum b.k (b.seedPorts xs) b.readerSend b.readerReply (T xs)
      a σ v (minimum b.k b.C b.ports b.z) := by
  let scan := fun x => (T x).scan
  let w := fieldsAt b.k b.C b.ports b.z scan xs
  let ch := channelsAt b.k b.C b.ports scan xs
  let S := slotAt b.k b.C b.ports b.z scan xs
  let D := processAt b.k b.C b.ports b.z scan b.rest b.back xs
  let G := (actualLog b.k b.C b.ports b.z scan xs).launching b.k
  let ok := frameOK b.k b.C b.ports b.z scan xs
  let E := S.seedScope D ok v G (a.guard D) a.input
  let pop := S.seedPopulated D ok v G (a.guard D) a.input
  have req := required b.k b.C b.ports b.z scan xs b.space
  have sc := w.screenRoom b.k (receiverPorts b.k (responsePorts b.k
    (variablePorts b.k b.C b.ports scan xs)))
  exact Searches.closeRows w b.k ch b.rest b.back (.zero 2) b.C b.restart H.build xs
    accepted req.wide req.fallback (Nat.le_of_lt req.common) rfl rfl
    (room b.k b.C b.ports b.z scan xs) req.route sc (fun _ => rfl) ok
    v.up E pop rfl (installed b.k b.C b.ports scan xs) (h xs).provides

def seedMinimumRows (h : b.seedValid a σ seed v H) (fixed : b.FixedRows L) :
    let xs := b.entire H L V
    b.z.seedMinimum b.k (b.seedPorts xs) b.readerSend b.readerReply (b.seedSymbols a σ seed xs)
      a σ v (minimum b.k b.C b.ports b.z) :=
  b.proveRows a σ v H (b.seedSymbols a σ seed) h _ (b.seedRows H L V fixed)

variable (scan : Term 2 → Term 2)
local notation "outP" => b.rest
local notation "inP" => b.back

def returnMinimumRows (fixed : b.FixedRows L)
    (empty : ∀ j, b.ports.unary (j+6) = .zero)
    (provide : ∀ xs, Instantiates V xs (channelsAt b.k b.C b.ports scan xs)
      trialWidth (trialContext b.k b.C b.ports b.z scan outP inP b.orig xs) (trialSlots b.k b.z)) :
    let xs := b.entire H L V
    b.z.minimumAt b.k (servicePorts b.k (searchPorts b.k b.C b.ports xs))
      (controllerSend b.k (selector b.k b.C b.ports b.z) outP) (controllerReply b.k (selector b.k b.C b.ports b.z) inP)
      b.orig (scan xs) (minimum b.k b.C b.ports b.z) := by
  let xs := b.entire H L V
  let w := fieldsAt b.k b.C b.ports b.z scan xs
  let ch := channelsAt b.k b.C b.ports scan xs
  let S := slotAt b.k b.C b.ports b.z scan xs
  let D := processAt b.k b.C b.ports b.z scan outP inP xs
  let B := Slot.shield D (.var 20) (.var 17) baseState.current (launchInput b.orig) (.var 27)
  let G := (actualLog b.k b.C b.ports b.z scan xs).opened b.k
  let v := Template.Root.fields (Δ₂ := hypotheses) b.k Uniform.width b.z.symbol
  let scope := S.trialScope D (frameOK b.k b.C b.ports b.z scan xs) v G B (launchInput b.orig) (.var 27)
    (requestState b.orig)
  let pop := S.trialPopulated D (frameOK b.k b.C b.ports b.z scan xs) v G B (launchInput b.orig) (.var 27)
    (requestState b.orig)
  have req := required b.k b.C b.ports b.z scan xs b.space
  have sc := w.screenRoom b.k (receiverPorts b.k (responsePorts b.k (variablePorts b.k b.C b.ports scan xs)))
  exact Searches.closeRows w b.k ch outP inP (.zero 2) b.C b.restart V.build xs (b.returnRows H L V fixed) req.wide req.fallback
    (Nat.le_of_lt req.common) rfl rfl (room b.k b.C b.ports b.z scan xs) req.route sc empty (frameOK b.k b.C b.ports b.z scan xs)
    v.up scope pop rfl (installed b.k b.C b.ports scan xs) (provide xs).provides

end Setup
end Physical
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack
