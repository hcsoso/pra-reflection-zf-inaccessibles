import TimeTravelZF.CertificateSessionMinimumRetainClose
import TimeTravelZF.CertificateSessionSeedLock
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Expressible
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Uniform (Fields hypotheses width)
open FamilyCode (inner)
variable {f g h : Term 2 → Term 2} (k : Nat) (z : Uniform.Fields)
set_option maxHeartbeats 450000


open Uniform.Fields.LaunchLog (frameAt stackAt)
open Pattern (Slots)

variable {m : Nat} {S : Term 2 → Slot 2}


open Uniform.Fields.LaunchLog (seedStack)

theorem startingAt (d : Nat) (hf : Expressible f) (hg : Expressible g) :
    Expressible (fun xs => ((varying z f g xs).launching k).tail d) := by
  have p : Expressible (fun xs => (varying z f g xs).property k) :=
    cons (const (.numeral 5)) (contents k z hf hg)
  have r : Expressible (fun xs => Assembly.neg ((varying z f g xs).initial k (z.predecessor k))) :=
    cons (const (.numeral 3)) (cons
      (cons (const (.numeral 5)) (cons (const (.numeral 2))
        (cons (const (z.predecessor k)) (cons (const (.numeral 2))
          (cons (const (Template.Root.rawLegal k width z.symbol 0
            (Inaccessible.Induction.language k).legal)) p))))) (const bottom))
  exact cons (raised d r) (const ((Uniform.ambient k).tail d))

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Expressible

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
set_option maxHeartbeats 650000
set_option maxRecDepth 8000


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


variable (a : SeedArgs) (σ : Slots 2 29) (v : Admissible hypotheses σ Uniform.width)

def seedWidth := Pattern.width Uniform.width 4
def seedSlots := extend (extend (extend (extend σ)))

def seedContextAt (xs : Term 2) :=
  let D := processAt k C P z scan rest back xs
  let S := slotAt k C P z scan xs
  let G := (actualLog k C P z scan xs).launching k
  (S.seedScope D (frameOK k C P z scan xs) v G (a.guard D) a.input).tail 3

theorem seedContextExpr (s : Expressible scan) :
    Expressible (seedContextAt k C P z scan rest back a σ v) := by
  let D := processAt k C P z scan rest back .zero
  exact Expressible.stackTail (searchFrame k C P z scan s) (frameOK k C P z scan)
    v.up (fun xs => ((actualLog k C P z scan xs).launching k).up) 3
    (Expressible.startingAt k z 4 (searchTest k C P z scan)
      (Expressible.journal k z (searchFrame k C P z scan s) (searchScreen k C P z scan)))
    (Slot.seedTrial D (a.guard D) a.input)

def SeedTemplate := ∀ xs, Instantiates F xs (channelsAt k C P scan xs)
  seedWidth (seedContextAt k C P z scan rest back a σ v xs) (seedSlots σ)

theorem seedTemplate (s : Expressible scan) :
    ∃ H, SeedTemplate k C P z scan rest back H a σ v := by
  obtain ⟨u,r⟩ := seedContextExpr k C P z scan rest back a σ v s
  obtain ⟨q,t⟩ := s.three
  exact ⟨⟨lift seedWidth,u,fun i => lift (seedSlots σ 0 i),q,fun i => lift (P.unary (i.val+2))⟩,
    fun xs => ⟨liftEq _ _,r xs,fun _ => liftEq _ _,t xs,fun _ => liftEq _ _⟩⟩

end Physical
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack
