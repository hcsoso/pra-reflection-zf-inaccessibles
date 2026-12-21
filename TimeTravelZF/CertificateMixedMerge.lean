import TimeTravelZF.CertificateMixedReunite
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan Library
open TreeScan.Travel TreeScan.Travel.Agreement Script.Scan
open TreeScan.Travel.Agreement.ProofTree.Depth
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open Inputs.Archive Inputs.Archive.Links
open Inputs ProofTree
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open Ledger
open Inaccessible.Induction
open NumericBridge.Tower (Site)
variable {n : Nat} {Δ : List (Formula n)} {G : Site n} {u f x c z a b t : Term n}
set_option maxHeartbeats 1800000


open Template (Row)
open Path.ArithmeticRead (direct directValid)
open Path (unary fromEnv)
open SourceProgram (value valueOk)
variable {w g : Term n}

namespace Descent
variable {k : Nat} {r : Fin 6 → Term n}


open NumericBridge.Tower.Runtime (extendsLog transferDestination identity realize)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.NumericalReply (validOutput)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.NumericalReply.Physical (fields body)
open ReplyAssembly (grow)
variable {l h p q : Term n}
namespace Redirect

def merge (ctx : Proof Δ (envOk w g)) (hr : ∀ i, Proof Δ (expression w (r i)))
    (hl : Proof Δ (expression w l)) (hh : Proof Δ (expression w h))
    (hz : Proof Δ (expression w z)) (hx : Proof Δ (expression w x))
    (hc : Proof Δ (expression w c)) (hp : Proof Δ (expression w p))
    (hq : Proof Δ (expression w q))
    (old : Row Δ w g (delivered k (oldWorld r l) u f x c z a))
    (more : Row Δ w g (ReplyAssembly.grow l h)) (out : Row Δ w g (ReplyAssembly.output k r h z a p q)) :
    Row Δ w g (Pattern.form (direct (merged r l h z a x c p q)) (combined k)) := by
  have ok : ∀ i, Proof Δ (expression w (merged r l h z a x c p q i)) :=
    ReplyAssembly.baseOk hr (fun i => Fin.cases hh (Fin.cases hz
      (Fin.cases (valueOk a _) (Fin.cases hp (Fin.cases hq (Fin.cases hl
        (Fin.cases hx (Fin.cases hc (fun j => Fin.elim0 j)))))))) i)
  let v := directValid ok
  let law := Template.Standard.applyFixed v (fromEnv ctx) (mergeLaw k)
  rw [← savedEq k r l h z a x c p q u f] at old
  rw [← growEq r l h z a x c p q] at more
  have e := ReplyAssembly.visible v freshArgs k
  unfold v at e
  rw [imageEq] at e
  let fresh := out.cast e.symmEq
  let last := Pattern.formProof v.valid (combined k)
  let b := Pattern.formProof v.valid (.imp (freshAt k) (combined k))
  let m := Pattern.formProof v.valid (.imp growth (.imp (freshAt k) (combined k)))
  exact ⟨_,applyRow ctx last (applyRow ctx b (applyRow ctx m law.check old.check)
    more.check) fresh.check⟩

end Redirect
end Descent
end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive