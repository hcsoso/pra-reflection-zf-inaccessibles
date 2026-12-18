import TimeTravelZF.BoundarySupplyHigherReachable
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

namespace Numerals
variable {M : Term n}

namespace Batch
variable {P Q : Term n}

namespace Supply
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open Source.Quote (num)
variable {pc xs : Term n} {idx depth nums : Nat} {term : Aux.Num} {Γ : Aux.Ctx}
variable {PC EnvCode Values fallback : Program 3}

namespace Physical
open ChoiceBatch (Link linked)
variable {log ctx cs key mark pivot tick₁ tick₂ credit hist₁ hist₂ : Term n}

open Travel.Agreement.ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (noteAt refAt)
variable {receiver : Term n}


namespace Opening
namespace Birth
open Cert.Vault.Special
open Prefix.Check (entries)
variable {ar past : Term n}

namespace OrdinaryCall
variable {table frame deps ann kids : Term n}

open Annotation (keyDot markDot keyData markData counter)
open Travel.Funding (required depth demand)

namespace Saved
open Track.Batch (Directed)
open Prefix.Check (project)
variable {Y Z : Term n}

namespace Dependencies
variable {book row : Term n}
open Travel (size)

variable {T : Term n}
open Track.Batch (packet)

namespace Scope
variable {ledger : Term n}
open Exit (neg)

namespace Coverage
variable {slots : Term n}
open Annotation (consEq)

namespace Directory
variable {dir orig ident : Term n}
open Links.History (item)

namespace Stage

namespace Mobile
variable {pool bound : Term n}

namespace RoofStep

variable {α υ : Nat} {child : Aux.Tree} {bs : List Bool} {env : Term n}
open Command (witnessSite higherBody)

open Positive.FirstCut (continueAt)
variable {cursorCode objectsCode : Program 3}

open Prefix.Check (paged)
open Ledger.Seal

open Regularity
open Ledger.Facts (pt)
variable {α₀ υ₀ : Nat}

open Paste.Route
open ObjectWalk (pairElim)

namespace Higher
open Aux.Boundary (higher localRoofs withHigher)

namespace Control
variable {init : Program 1} {step rest : Program 3}

open Travel.Birth (boundedEdge)



def liftChecks {xs cs : Term n} (a : Term n) (Γ : Aux.Ctx)
    (old : Proof Δ (Context.checks N p s log w (val (Source.Quote.contextP Γ)) xs cs)) :
    Proof Δ (Context.checks N p s log (Env.extended false w a)
      (val (Source.Quote.contextP (Γ.map Aux.F.lift))) xs (ObjectLift.lifted w a xs cs Γ)) := by
  match Γ with
  | [] =>
    have e := (mapOne Lists.size (Library.Encode.zero (Δ := Δ))).eqTrans sizeNil
    exact .conjIntro (.conjLeft old) (.conjIntro (.conjLeft (.conjRight old))
      ((mapTwo (Inputs.check (Inputs.inspect Context.test)) e (.refl _)).eqTrans (Inputs.empty _ _)))
  | A :: rest =>
    have eg := Library.Encode.cons (Library.Encode.ident (Δ := Δ) (Source.Quote.form A))
      (Library.Encode.ident (Source.Quote.contextP rest))
    have eh := Library.Encode.cons (Library.Encode.ident (Δ := Δ) (Source.Quote.form A.lift))
      (Library.Encode.ident (Source.Quote.contextP (rest.map Aux.F.lift)))
    have base := Cert.Vault.Rows.rewrite eg (.refl _) (.refl _) old
    have ex := Cert.Vault.Rows.decompose (Proof.conjLeft base)
    have ec := Cert.Vault.Rows.decompose (Proof.conjLeft (Proof.conjRight base))
    have parts := Cert.Vault.Rows.rewrite (.refl _) ex ec base
    have head := Context.take (Store.headRow parts)
    have tail := liftChecks (xs := tl xs) (cs := tl cs) a rest (Cert.Vault.Rows.tail parts)
    exact Cert.Vault.Rows.rewrite eh.symmEq ex.symmEq (.refl _)
      (Context.add tail (ObjectLift.liftOne a A head))

def liftAll (a : Term n) (Γ : Aux.Ctx)
    (old : Proof Δ (aligned N p s log L w (val (Source.Quote.contextP Γ)) xs cs)) :
    Proof Δ (aligned N p s log L (Env.extended false w a)
      (val (Source.Quote.contextP (Γ.map Aux.F.lift))) xs (ObjectLift.lifted w a xs cs Γ)) := by
  let v := Env.extended false w a
  have checked := Proof.conjLeft old
  have r₁ := Proof.conjRight old
  have r₂ := Proof.conjRight r₁
  have r₃ := Proof.conjRight r₂
  have ledger := Ledger.Slots.mapped Aux.F.lift v (fun A ⦃_ _⦄ => Ledger.Slots.liftObj A a)
    Γ checked (Proof.conjLeft r₁)
  have inspect := Inspect.mapped Aux.F.lift v (fun A => Inputs.Archive.Links.Signature.objects A Nat.succ)
    Γ checked (Proof.conjLeft r₂)
  have geo := GeometrySlots.mapped Aux.F.lift v (fun A ⦃_ _⦄ => GeometrySlots.liftObj A a)
    Γ checked (Proof.conjLeft r₃)
  have phys := Edges.mapped Aux.F.lift v (fun A ⦃_ _⦄ => Edges.liftObj A a)
    Γ checked (Proof.conjRight r₃)
  exact .conjIntro (liftChecks a Γ checked) (.conjIntro ledger (.conjIntro inspect (.conjIntro geo phys)))

end Control
end Higher
end RoofStep
end Mobile
end Stage
end Directory
end Coverage
end Scope
end Dependencies
end Saved
end OrdinaryCall
end Birth
end Opening
end Physical
end Supply
end Batch
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
