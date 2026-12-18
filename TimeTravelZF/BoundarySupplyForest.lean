import TimeTravelZF.BoundarySupplyList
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


/-- Each entry records a single dependency of a later log position.
All entries use the same physical archive and proof table. -/
def checked (k : Nat) (N p table log book : Term n) :=
  Entries.allAt (test k) book (context N p table log)

def empty (k : Nat) (N p table log : Term n) :
    Proof Δ (checked k N p table log .zero) := Entries.nil _ _

def read (all : Proof Δ (checked k N p table log book))
    (hit : Proof Δ (Travel.slot book i (datum j f x t r w m u l A B c C D))) :
    Proof Δ (valid k N p table log j f x t r w m u l A B c C D) :=
  decode (Entries.get all hit)

def add (all : Proof Δ (checked k N p table log book))
    (new : Proof Δ (valid k N p table log j f x t r w m u l A B c C D)) :
    Proof Δ (checked k N p table log (Travel.snoc book (datum j f x t r w m u l A B c C D))) :=
  Entries.append all (encode new)

def move (all : Proof Δ (checked k N p table log book))
    (step : ∀ {U : Formula n} {j f x t r w m u l A B c C D : Term n},
      Proof (U :: Δ) (anchored k N p table log j f x t r w m u l A B c C D) →
      Proof (U :: Δ) (anchored k N P table s j f x t r w m u l A B c C D)) :
    Proof Δ (checked k N P table s book) := by
  refine Entries.build (.impIntro ?_)
  let a := Inputs.witness (Entries.step (test k)) (size book) (pair book (context N P table s))
  let row := Env.get book a
  let U := Inputs.inRange book a
  have eq := unpair (Δ := U :: Δ) row
  have hit := (Inputs.available (g := book) (i := a) (Δ := U :: Δ) assumeEq).eqTrans
    (mapOne .succ eq.symmEq)
  have data := read (PRA.under _ all) hit
  have newer := step (Proof.conjRight data)
  exact (mapTwo (test k) eq.symmEq (.refl _)).eqTrans
    (encode (.conjIntro (.conjLeft data) newer))

def extendLog (y : Term n) (all : Proof Δ (checked k N p table log book)) :
    Proof Δ (checked k N p table (Travel.snoc log y) book) :=
  move all (fun h => growLog y h)

def extendArchive (b : Term n) (all : Proof Δ (checked k N p table log book)) :
    Proof Δ (checked k N (savedPage p b) table log book) :=
  move all (fun h => growArchive b h)

def through (ok : Proof Δ (Inputs.passes (checkCode k policy) j g))
    (le : Proof Δ (Internal.lower j i))
    (all : Proof Δ (checked k N (Pages.pages k policy g i) table log book)) :
    Proof Δ (checked k N (Pages.pages k policy g j) table log book) :=
  move all (fun h => wait (PRA.under _ ok) (PRA.under _ le) h)

def throughInPRA (k : Nat) (policy : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all
      (.imp (Inputs.passes (checkCode k policy) (.var 4) (.var 6))
      (.imp (Internal.lower (.var 4) (.var 5))
      (.imp (checked k (.var 3) (Pages.pages k policy (.var 6) (.var 5)) (.var 2) (.var 1) (.var 0))
        (checked k (.var 3) (Pages.pages k policy (.var 6) (.var 4)) (.var 2) (.var 1) (.var 0)))))))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact through (i := .var 5) (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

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
