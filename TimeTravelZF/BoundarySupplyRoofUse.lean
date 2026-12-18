import TimeTravelZF.BoundarySupplyRoofAnswer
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

open Ledger.Facts (pt)

def atChild (α υ : Nat) (w : Term n)
    (h : Proof Δ (between k t (pt w (.numeral α)) y (pt w (.numeral υ)))) :
    let v := Env.extended false w y
    Proof Δ (between k t (pt v (.numeral (α+1))) (pt v .zero) (pt v (.numeral (υ+1)))) := by
  have e := Proof.conjLeft (Env.extendEq (Δ := Δ) false w y)
  have head := (mapTwo getDefault e (.refl .zero)).eqTrans (Env.first _ _)
  have tail := fun (a : Nat) =>
    (mapTwo getDefault e (.refl (.numeral (a+1)))).eqTrans (Env.next _ _ (.numeral a))
  exact .conjIntro ((mapTwo (Machine.roof k) (.refl _) head).eqTrans (.conjLeft h))
    (.conjIntro ((mapTwo Lists.member (.refl _) (mapTwo .pairCode (tail α) head)).eqTrans
      (.conjLeft (.conjRight h)))
      ((mapTwo Lists.member (.refl _) (mapTwo .pairCode head (tail υ))).eqTrans
        (.conjRight (.conjRight h))))

def response (k α υ : Nat) (driver : Program 3) (g i q log w : Term n) :=
  let later := here k driver g (.unary .succ i)
  let y := width k (here k driver g i).board
  let v := Env.extended false w y
  let s := snapshot k later.log later.board
  Formula.conj (Context.usable (header g).budget q s log w
      (formulaAt α υ) (answerAt y) (certificate α υ w y))
    (between k later.board (pt v (.numeral (α+1))) (pt v .zero) (pt v (.numeral (υ+1))))

def respond (α υ : Nat) (q log w : Term n)
    (out : Proof Δ (effect k driver g i (pt w (.numeral α)) (pt w (.numeral υ)))) :
    Proof Δ (response k α υ driver g i q log w) :=
  .conjIntro (Context.useExact (checked α υ _ _ log w (freshSelf out)))
    (atChild α υ w (.conjLeft (.conjRight (.conjRight (.conjRight out)))))

def respondLaw (k α υ : Nat) (driver : Program 3) (g i q log w : Term n) :=
  Formula.imp (effect k driver g i (pt w (.numeral α)) (pt w (.numeral υ)))
    (response k α υ driver g i q log w)

def respondLawProof (k α υ : Nat) (driver : Program 3) (g i q log w : Term n) :
    Proof Δ (respondLaw k α υ driver g i q log w) :=
  .impIntro (respond α υ q log w (.logical (.premise .zero)))

def respondInPRA (k α υ : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (respondLaw k α υ driver
      (.var 4) (.var 3) (.var 2)
      (.var 1) (.var 0))))))) := by
  repeat apply Proof.allIntro
  exact respondLawProof k α υ driver _ _ _ _ _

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
