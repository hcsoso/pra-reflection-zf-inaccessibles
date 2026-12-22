import TimeTravelZF.CertificateSessionMinimumRootSub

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

open Loaded.ArithmeticSeed (baseAt)
open Transfer
variable {z : Fields} {k : Nat} {T : Signed.Formula} {ok : T.arity ≤ m}

def sourceExtras (k : Nat) (T : Signed.Formula) (ok : T.arity ≤ m) :=
  extras (Funded.term k T ok) (baseAt k T ok)

theorem designMatch (k : Nat) (T : Signed.Formula) (ok : T.arity ≤ m) :
    (fun i => (design k i).subst (values k T ok)) = sourceExtras k T ok := by
  unfold design
  rw [extrasSub,appendSub,priorSub,Restart.Cutoff.rootSub]
  let M := Funded.model T ok
  let a := Funded.term k T ok
  change extras a ((prior k (M.input k a)).append k (M.input k a)
    (Transfer.Specialize.actual T (Reflection.variables m))) = _
  rw [priorAt]
  rfl

theorem rootMatch (h : Genuine z k T ok) :
    Pattern.Matches (two m T.code) (z.rootSlots k) (sourceExtras k T ok) := by
  rw [← designMatch]
  exact Pattern.plugMatches (withFormulaMatch h) (design k)

def headArgs (k : Nat) (M : Funded.Model) (a : Term n) : Fin 4 → Term n :=
  Fin.cases (firstArgs k (.unary (M.fuel k) a) a) (Layout.inputs k M a)

theorem startMatch (h : Genuine z k T ok) :
    Pattern.Matches (two m T.code) (z.startSlots k)
      (headArgs k (Funded.model T ok) (Funded.term k T ok)) := by
  have v := Pattern.plugMatches (firstMatch h) (startPattern k)
  intro d i
  refine Fin.cases ?_ (fun j => v d j.succ) i
  have u := v d 0
  change _ = term (Pattern.up ((firstArgs k (.var 1) (.var 0)).subst
    (Layout.inputs k (Funded.model T ok) (Funded.term k T ok))) d) at u
  rw [firstSub] at u
  exact u

def combine (a : Fin 4 → Term n) (b : Fin 6 → Term n) : Fin 10 → Term n :=
  Fin.cases (a 0) (Fin.cases (a 1) (Fin.cases (a 2) (Fin.cases (a 3) b)))

theorem joinMatch {ρ : Fin n → Nat} {σ : Slots n 4} {τ : Slots n 6}
    {a : Fin 4 → Term r} {b : Fin 6 → Term r}
    (ha : Pattern.Matches ρ σ a) (hb : Pattern.Matches ρ τ b) :
    Pattern.Matches ρ (join σ τ) (combine a b) := by
  intro d i
  exact Fin.cases (ha d 0) (Fin.cases (ha d 1) (Fin.cases (ha d 2)
    (Fin.cases (ha d 3) (hb d)))) i

def source (k : Nat) (T : Signed.Formula) (ok : T.arity ≤ m) : Fin 29 → Term (m+1) :=
  fun i => (layout k i).subst (combine
    (headArgs k (Funded.model T ok) (Funded.term k T ok)) (sourceExtras k T ok))

theorem physicalMatch (h : Genuine z k T ok) :
    Pattern.Matches (two m T.code) (z.physicalSlots k) (source k T ok) :=
  Pattern.plugMatches (joinMatch (startMatch h) (rootMatch h)) (layout k)

end SeedInput
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
