import TimeTravelZF.BoundarySupplyMobileMove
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

def landing (k : Nat) (driver : Program 3) (ledger dir g i table log book F _X T R W M v L I J E P Q f bound pool : Term n) :=
  let slots := Env.get dir (Links.number R)
  let z := Env.get book (indexOf R slots f)
  let q := ChoiceBatch.pasteData (header g).budget (markDot T) (Annotation.origin T) L I J E P Q
  Formula.conj (delivered k driver g i table F T W M v L I J E P Q)
    (.conj (Internal.lower (Links.number R) (.unary .succ (Links.number (childRef R f))))
    (.conj (state k driver ledger dir g (.unary .succ i) table log book f (childValue T R f)
          (childNote R f) (childRef R f) (fst (snd (snd (fst z))))
        (snd (snd (snd (fst z))))
        (fst (fst (snd z)))
        (fst (snd (fst (snd z))))
        (snd (snd (fst (snd z))))
        (fst (fst (snd (snd z))))
        (snd (fst (snd (snd z))))
        (fst (snd (snd (snd z))))
        (snd (snd (snd (snd z)))))
      (live k driver g (.unary .succ i) table log bound (image k pool v q))))

def resume (old : Proof Δ (state k driver ledger dir g i table log book F X T R W M v L I J E P Q))
    (ask : Proof Δ (mem (Links.context R) (neg f)))
    (cmd : Proof Δ (.eq (inputAt k driver g i) (.unary returnCode (packet T R M))))
    (grade : Proof Δ (Internal.lower (here k driver g i).grade (Denials.rank F)))
    (active : Proof Δ (live k driver g i table log bound pool))
    (le : Proof Δ (Internal.lower (Denials.rank F) bound)) :
    Proof Δ (landing k driver ledger dir g i table log book F X T R W M v L I J E P Q f bound pool) := by
  have step := stepLawProof (Δ := Δ) k driver ledger dir g i table log book F X T R W M v L I J E P Q f
  have trip := Proof.impElim (.impElim (.impElim (.impElim step old) ask) cmd) grade
  have done := Proof.conjLeft trip
  have out := Proof.conjRight trip
  exact .conjIntro done (.conjIntro (.conjLeft out)
    (.conjIntro (.conjRight out) (move active done le)))

def resumeLaw (k : Nat) (driver : Program 3) (ledger dir g i table log book F X T R W M v L I J E P Q f bound pool : Term n) :=
  Formula.imp (state k driver ledger dir g i table log book F X T R W M v L I J E P Q)
    (.imp (mem (Links.context R) (neg f))
    (.imp (.eq (inputAt k driver g i) (.unary returnCode (packet T R M)))
    (.imp (Internal.lower (here k driver g i).grade (Denials.rank F))
    (.imp (live k driver g i table log bound pool)
    (.imp (Internal.lower (Denials.rank F) bound)
      (landing k driver ledger dir g i table log book F X T R W M v L I J E P Q f bound pool))))))

def resumeLawProof (k : Nat) (driver : Program 3) (ledger dir g i table log book F X T R W M v L I J E P Q f bound pool : Term n) :
    Proof Δ (resumeLaw k driver ledger dir g i table log book F X T R W M v L I J E P Q f bound pool) := by
  unfold resumeLaw
  repeat apply Proof.impIntro
  exact resume (ledger := ledger) (dir := dir) (g := g) (i := i) (table := table) (log := log) (book := book) (F := F) (X := X) (T := T) (R := R) (W := W) (M := M) (v := v) (L := L) (I := I) (J := J) (E := E) (P := P) (Q := Q) (f := f) (bound := bound) (pool := pool)
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

def resumeInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (resumeLaw k driver
      (.var 22) (.var 21) (.var 20) (.var 19) (.var 18) (.var 17) (.var 16) (.var 15) (.var 14) (.var 13) (.var 12) (.var 11)
      (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact resumeLawProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _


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
