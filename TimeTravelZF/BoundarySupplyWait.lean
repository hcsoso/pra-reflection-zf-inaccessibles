import TimeTravelZF.BoundarySupplyArchiveGrowth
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


/-- The two archives need only agree at the actual marker slot. -/
def slide (old : Proof Δ (onPage k N p v table log f x t r w m u l A B c C D))
    (hit : Proof Δ (Travel.slot P B u)) :
    Proof Δ (onPage k N P v table log f x t r w m u l A B c C D) := by
  have link := ChoiceBatch.unpack (Proof.conjLeft (.conjRight old))
  have dst : Link Δ k N P v (keyDot t) (markDot t) u (Annotation.origin t) l A B c C D :=
    { link with past := hit }
  have value := Proof.conjLeft old
  have ticket := Proof.conjLeft value
  have data := Proof.conjRight ticket
  have current := Proof.conjRight data
  have held := Proof.conjLeft current
  have live := Denials.unpack held
  have stamp := leftField (rightField (Copy.markEq link current))
  have eq := (Inputs.value live.page).symmEq.eqTrans (Inputs.value
    ((mapTwo Lists.lookup (.refl _) stamp).eqTrans (pageSlot k v link.past)))
  have page := ((mapTwo Lists.lookup (.refl _) stamp).eqTrans (pageSlot k v hit)).eqTrans
    (mapOne .succ eq.symmEq)
  have ds := sameDots (Δ := Δ) k p P v
  have gs := sameGraph (Δ := Δ) k p P v
  have moved := Denials.rebase held (fun h => (mapTwo Lists.lookup ds (.refl _)).eqTrans h)
    (fun h => (mapTwo Lists.lookup ds (.refl _)).eqTrans h) (fun _ => page)
  have tail := Proof.conjRight value
  have src := Proof.conjRight tail
  have frame := Proof.conjRight src
  exact .conjIntro (.conjIntro
    (.conjIntro (.conjLeft ticket) (.conjIntro (.conjLeft data)
      (.conjIntro moved (changeMem gs (.conjRight current)))))
    (.conjIntro (.conjLeft tail) (.conjIntro (.conjLeft src)
      (.conjIntro (.conjLeft frame) ((unchanged k p P v).ready (.conjRight frame))))))
    (.conjIntro dst.give (.conjRight (.conjRight old)))

def wait (ok : Proof Δ (Inputs.passes (checkCode k policy) j g))
    (le : Proof Δ (Internal.lower j i))
    (old : Proof Δ (anchored k N (Pages.pages k policy g i) table log a f x t r w m u l A B c C D)) :
    Proof Δ (anchored k N (Pages.pages k policy g j) table log a f x t r w m u l A B c C D) := by
  have range := Proof.conjLeft old
  have page := Proof.conjRight (.conjRight old)
  have link := ChoiceBatch.unpack (Proof.conjLeft (.conjRight page))
  have addr := Pages.keep ok le (Inputs.available (Proof.conjRight range))
  have next := slide page (Pages.keep ok le link.past)
  exact .conjIntro (.conjIntro (.conjLeft range) (Grid.inside addr))
    (.conjIntro (.conjLeft (.conjRight old)) (changeBoard (.refl _) (Inputs.value addr) next))

def delay (k : Nat) (driver : Program 3) (g i j table log a f x t r w m u l A B c C D : Term n) :=
  Formula.imp (Inputs.passes (checkCode k (compile k driver)) j g)
    (.imp (Internal.lower j i)
    (.imp (anchored k (header g).budget (here k driver g i).log table log a f x t r w m u l A B c C D)
      (anchored k (header g).budget (here k driver g j).log table log a f x t r w m u l A B c C D)))

def delayProof (k : Nat) (driver : Program 3) (g i j table log a f x t r w m u l A B c C D : Term n) :
    Proof Δ (delay k driver g i j table log a f x t r w m u l A B c C D) :=
  .impIntro (.impIntro (.impIntro (wait (i := i) (policy := compile k driver)
    (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero)))))

def delayInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (delay k driver
      (.var 18) (.var 17) (.var 16) (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9)
      (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact delayProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _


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
