import TimeTravelZF.BoundaryTableLiftEdges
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

namespace Direct
open ByTable (checks)

namespace Retention
open Source.Quote (form contextP)
open ObjectLift (liftBindings)
open Library.Encode (ident)

def liftedTree (w a x c : Term n) (A : Aux.F) :=
  NumericLift.rebuild A.lift (Env.extended false w a) x c

def liftedBook (w a xs cs : Term n) : Aux.Ctx → Term n
  | [] => cs
  | A :: rest => TreeScan.push (liftedTree w a (hd xs) (hd cs) A) (liftedBook w a (tl xs) (tl cs) rest)

def liftAt (a : Term n) (A : Aux.F)
    (old : Proof Δ (Parametric.Checked.usable ByTable.testAt N table s log w (val (form A)) x c))
    (phys : Proof Δ (Ledger.Physical.ok s c)) :
    let v := Env.extended false w a
    let tree := liftedTree w a x c A
    Proof Δ (.conj (Parametric.valid ByTable.testAt N table s log v (val (form A.lift)) x tree)
      (Ledger.Physical.ok s tree)) := by
  have eq := Proof.conjRight old
  have base := liftBindings (Δ := Δ) w a
  let owner := Context.owner c
  have e : ObjectLift.Bindings Δ id Nat.succ owner (Env.extended false w a) :=
    ⟨ObjectLift.rewriteReads (Proof.conjLeft eq).symmEq (.refl _) base.actual,
      ObjectLift.rewriteReads (mapTwo (Lists.transform (.proj 1)) (Proof.conjLeft eq).symmEq (.refl .one))
        (.refl _) base.marked⟩
  have link : Proof Δ (Cert.Vault.Correspondence.agreement (Env.extended false w a) owner
      (val (form A.lift)) (val (form A))) :=
    (Library.Partial.Walk.codeEq _ _).eqTrans ((Library.Partial.objectLift w a A).eqTrans
      ((Library.Partial.Walk.codeEq _ _).symmEq.eqTrans
        (Cert.Vault.Frozen.codeEq (Proof.conjRight eq) (.refl _))))
  have tree : Proof Δ (Parametric.valid ByTable.testAt N table s log owner (val (form (A.rename id))) x c) := by
    rw [ObjectLift.identity]
    exact .conjLeft old
  refine .conjIntro (TableLift.correct A e ?_ tree) (Ledger.Seal.TableEdges.objects A e tree phys)
  rw [ObjectLift.identity]
  exact link.symmEq

def liftRows {xs cs : Term n} (a : Term n) (Γ : Aux.Ctx)
    (old : Proof Δ (both N table s log w (val (contextP Γ)) xs cs)) :
    Proof Δ (both N table s log (Env.extended false w a)
      (val (contextP (Γ.map Aux.F.lift))) xs (liftedBook w a xs cs Γ)) := by
  match Γ with
  | [] =>
    have e := (mapOne Lists.size (Library.Encode.zero (Δ := Δ))).eqTrans sizeNil
    have logical := Proof.conjLeft old
    exact .conjIntro (.conjIntro (.conjLeft logical) (.conjIntro (.conjLeft (.conjRight logical))
      ((mapTwo (Inputs.check (Inputs.inspect (Parametric.Checked.test ByTable.testAt))) e (.refl _)).eqTrans
        (Inputs.empty _ _)))) (.conjRight old)
  | A :: rest =>
    have eg := Library.Encode.cons (Library.Encode.ident (Δ := Δ) (form A))
      (Library.Encode.ident (contextP rest))
    have eh := Library.Encode.cons (Library.Encode.ident (Δ := Δ) (form A.lift))
      (Library.Encode.ident (contextP (rest.map Aux.F.lift)))
    have base := Cert.Vault.Rows.rewrite eg (.refl _) (.refl _) (Proof.conjLeft old)
    have ex := Cert.Vault.Rows.decompose (Proof.conjLeft base)
    have ec := Cert.Vault.Rows.decompose (Proof.conjLeft (Proof.conjRight base))
    have parts := Cert.Vault.Rows.rewrite (.refl _) ex ec base
    have physical := Cert.Vault.Rows.rewrite eg ex ec (Proof.conjRight old)
    have head := liftAt a A (Parametric.Checked.take (op := ByTable.testAt) (Store.headRow parts))
      ((Ledger.Physical.testEq _ _ _ _).symmEq.eqTrans (Store.headRow physical))
    have tail := liftRows (xs := tl xs) (cs := tl cs) a rest
      (.conjIntro (Cert.Vault.Rows.tail parts) (Cert.Vault.Rows.tail physical))
    exact .conjIntro
      (Cert.Vault.Rows.rewrite eh.symmEq ex.symmEq (.refl _)
        (ByTable.extend (.conjLeft tail) (.conjLeft head)))
      (Cert.Vault.Rows.rewrite eh.symmEq ex.symmEq (.refl _)
        (Ledger.Physical.add (.conjRight tail) (.conjRight head)))

end Retention
end Direct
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
