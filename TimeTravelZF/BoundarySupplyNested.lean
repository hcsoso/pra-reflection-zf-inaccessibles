import TimeTravelZF.BoundarySupplyShiftCall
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

namespace Copy

variable {T : Term n}

def continued (k : Nat) (driver : Program 3) (g i table log f t r w m u l A B c C D v q : Term n) :=
  let note := packetNote k v q t A B c C D
  let images := translated k v m
  let next := Term.unary .succ i
  let kept := armed k driver g next table log f (payload k v t) note r w images u l A B
    (remaining c q) (translated k v C) (translated k v D)
  let cmd := Term.unary returnCode (Track.Batch.packet note r images)
  Formula.conj kept (.imp (.eq (inputAt k driver g next) cmd)
    (delivered k driver g next table f note w images u l A B (remaining c q)
      (translated k v C) (translated k v D)))

/-- A lower-ranked ordinary argument survives the outer call, with a
command for using it again. Both steps use the physical board. -/
def nested (k : Nat) (driver : Program 3) (g i table log f x t r w m u l A B c C D F T W M v L I J E P Q : Term n) :=
  let q := ChoiceBatch.pasteData (header g).budget (markDot T) (Annotation.origin T) L I J E P Q
  Formula.imp (armed k driver g i table log f x t r w m u l A B c C D)
    (.imp (delivered k driver g i table F T W M v L I J E P Q)
    (.imp (Internal.lower (Denials.rank F) (required f))
      (continued k driver g i table log f t r w m u l A B c C D v q)))

def nest (old : Proof Δ (armed k driver g i table log f x t r w m u l A B c C D))
    (done : Proof Δ (delivered k driver g i table F T W M v L I J E P Q))
    (sub : Proof Δ (Internal.lower (Denials.rank F) (required f))) :
    let q := ChoiceBatch.pasteData (header g).budget (markDot T) (Annotation.origin T) L I J E P Q
    Proof Δ (continued k driver g i table log f t r w m u l A B c C D v q) := by
  have head := Proof.conjLeft done
  have receipt := Proof.conjLeft (Proof.conjRight head)
  have step := Proof.conjLeft receipt
  have room := extendBound (Proof.conjRight (Proof.conjRight receipt)) sub
  have kept := across old step room
  have grade := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight step)))
  have bound := replaceBound grade.symmEq (.refl _) (withinPrev sub)
  have eq := decodeCall kept (.refl _)
  refine .conjIntro kept (.impIntro ?_)
  exact fire (PRA.under _ kept) (PRA.under _ (.conjLeft head))
    (PRA.under _ (.conjLeft (.conjRight step)))
    (Proof.eqTrans assumeEq (PRA.under _ eq)) (PRA.under _ bound)

def nestedProof (k : Nat) (driver : Program 3) (g i table log f x t r w m u l A B c C D F T W M v L I J E P Q : Term n) :
    Proof Δ (nested k driver g i table log f x t r w m u l A B c C D F T W M v L I J E P Q) := by
  unfold nested
  dsimp only
  repeat apply Proof.impIntro
  exact nest (F := F) (T := T) (W := W) (M := M) (L := L) (I := I) (J := J) (E := E)
    (P := P) (Q := Q) (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) assumeEq

def nestedInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (nested k driver
      (.var 27) (.var 26) (.var 25) (.var 24) (.var 23) (.var 22) (.var 21) (.var 20) (.var 19) (.var 18) (.var 17) (.var 16) (.var 15) (.var 14)
      (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact nestedProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end Copy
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
