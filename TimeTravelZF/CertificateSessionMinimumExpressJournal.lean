import TimeTravelZF.CertificateSessionMinimumDeriveExpression
import TimeTravelZF.CertificateSessionHistoryStartPrepared

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Expressible
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Uniform (Fields hypotheses width)
open FamilyCode (inner)
variable {f g h : Term 2 → Term 2} (k : Nat) (z : Uniform.Fields)
set_option maxHeartbeats 450000

theorem raised (d : Nat) (hf : Expressible f) :
    Expressible (fun xs => Nat.repeat raisedGoal d (f xs)) := by
  induction d with
  | zero => exact hf
  | succ d ih => exact binary Shift.form ih (const .zero)

theorem logged (σ : Pattern.Slots 2 29) (a : Term 2) (hf : Expressible f) :
    Expressible (fun xs => FamilyCode.logged σ (f xs) a) := by derive_expression

theorem recorded (w : Term 2) (hf : Expressible f) :
    Expressible (fun xs => RootCode.record w (f xs)) := by derive_expression

theorem sites (σ : Pattern.Slots 2 29) (hf : Expressible f) :
    Expressible (fun xs => JournalCode.sites σ (f xs) (.var 10)) := by derive_expression

theorem augmented (hf : Expressible f) (hg : Expressible g) :
    Expressible (fun xs => Assembly.conj (RootCode.record (FamilyCode.inner width) (f xs))
      (z.siteCode k (g xs))) := by
  exact cons (const _) (cons (recorded _ hf) (sites _ (gate hg)))

def varying (z : Uniform.Fields) (f g : Term 2 → Term 2) (xs : Term 2) : Uniform.Fields :=
  ⟨z.symbol,f xs,g xs⟩

theorem contents (hf : Expressible f) (hg : Expressible g) :
    Expressible (fun xs => (varying z f g xs).contents k) := by
  dsimp only [Uniform.Fields.contents,Uniform.Fields.front,Uniform.Fields.back,
    Uniform.Fields.localForm,Uniform.Fields.journal,Uniform.Fields.archive,Uniform.Fields.credit,
    Uniform.Fields.input,varying,FamilyCode.archive,FamilyCode.credit]
  derive_expression

theorem denied (a : Term 2) (hf : Expressible f) :
    Expressible (fun xs => Assembly.neg (Template.Root.rawFurther k width a
      (Inaccessible.Induction.language k) (f xs))) := by derive_expression

theorem latest (a : Term 2) (hf : Expressible f) :
    Expressible (fun xs => Maximal.finalRow (Inaccessible.Induction.language k) a (f xs)) := by
  derive_expression

theorem opened (hf : Expressible f) (hg : Expressible g) (d : Nat) :
    Expressible (fun xs => ((varying z f g xs).opened k).tail (d+1)) := by
  have c := contents k z hf hg
  have p : Expressible (fun xs => (varying z f g xs).property k) :=
    cons (const (.numeral 5)) c
  have r := latest k (Layout.amount k (z.input 0)) p
  have u := denied k z.symbol p
  exact cons (raised (d+1) c)
    (cons (raised (d+2) p)
      (cons (raised (d+2) u) (cons (raised (d+2) r)
        (cons (raised (d+3) (cons (const (.numeral 5)) r))
          (const ((Uniform.ambient k).tail (d+3)))))))

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Expressible
