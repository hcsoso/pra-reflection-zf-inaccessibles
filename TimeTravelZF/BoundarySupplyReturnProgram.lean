import TimeTravelZF.BoundarySupplyRoundTrip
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


def readRequest (z : Term n) := request (noteAt z) (sourceF (refAt z))

def returnCode : Program 1 := Inputs.Test.term (readRequest (.var 0))

def returnEq (z : Term n) : Proof Δ (.eq (.unary returnCode z) (readRequest z)) := by
  have h := Inputs.Test.termEq (Δ := Δ) (Fin.cases z Fin.elim0) (readRequest (.var 0))
  simp only [readRequest,request,askTrip,Command.ticket,addr,Denials.rank,sourceF,refAt,noteAt,
    keyDot,markDot,Annotation.origin,pair,fst,snd,Term.subst_binary,Term.subst_unary,
    Term.subst_one,Term.subst] at h
  exact h

def decodeCall (old : Proof Δ (armed k driver g i table log f x t r w m u l A B c C D))
    (slot : Proof Δ (.eq z (Track.Batch.packet t r m))) :
    Proof Δ (.eq (.unary returnCode z) (request t f)) := by
  have source := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjLeft old)))
  have note := leftField slot
  have ref := leftField (rightField slot)
  have eq := (mapOne .leftCode (mapOne .rightCode ref)).eqTrans source
  have key := mapOne .leftCode note
  have mark := mapOne .leftCode (mapOne .rightCode note)
  have origin := mapOne .leftCode (mapOne .rightCode (mapOne .rightCode note))
  exact (returnEq z).eqTrans (mapTwo .pairCode (.refl _)
    (mapTwo .pairCode (mapOne gradeCode eq)
      (mapTwo .pairCode key (mapTwo .pairCode mark (mapTwo .pairCode mark origin)))))

def dispatch (reader : Program 3) := returnCode.apply₁ reader

def dispatchEq (reader : Program 3) (i v g : Term n) :
    Proof Δ (.eq (.ternary (dispatch reader) i v g) (.unary returnCode (.ternary reader i v g))) :=
  unaryComp returnCode reader (triple i v g) (.refl _)

def invoke {reader : Program 3}
    (old : Proof Δ (armed k driver g i table log f x t r w m u l A B c C D))
    (checked : Proof Δ (Inputs.passes (checkCode k (compile k driver)) i g))
    (now : Proof Δ (current k (compile k driver) g i))
    (branch : Proof Δ (.eq (inputAt k driver g i) (.ternary (dispatch reader) i (regs k driver g i) g)))
    (slot : Proof Δ (.eq (.ternary reader i (regs k driver g i) g) (Track.Batch.packet t r m)))
    (le : Proof Δ (Internal.lower (here k driver g i).grade (Denials.rank f))) :
    Proof Δ (delivered k driver g i table f t w m u l A B c C D) :=
  fire old checked now (branch.eqTrans ((dispatchEq _ _ _ _).eqTrans (decodeCall old slot))) le

/-- The caller supplies an index into its list of tracked proof inputs.
The packet determines both the physical address and the requested grade. -/
def select (packets index : Program 3) := getDefault.apply₂ packets index

def selectEq (packets index : Program 3) (i v g : Term n)
    (hit : Proof Δ (Travel.slot (.ternary packets i v g) (.ternary index i v g) z)) :
    Proof Δ (.eq (.ternary (select packets index) i v g) z) :=
  (binaryComp getDefault packets index (triple i v g) (.refl _) (.refl _)).eqTrans (Inputs.value hit)

def invokeSlot {packets index : Program 3}
    (old : Proof Δ (armed k driver g i table log f x t r w m u l A B c C D))
    (checked : Proof Δ (Inputs.passes (checkCode k (compile k driver)) i g))
    (now : Proof Δ (current k (compile k driver) g i))
    (branch : Proof Δ (.eq (inputAt k driver g i)
      (.ternary (dispatch (select packets index)) i (regs k driver g i) g)))
    (hit : Proof Δ (Travel.slot (.ternary packets i (regs k driver g i) g)
      (.ternary index i (regs k driver g i) g) (Track.Batch.packet t r m)))
    (le : Proof Δ (Internal.lower (here k driver g i).grade (Denials.rank f))) :
    Proof Δ (delivered k driver g i table f t w m u l A B c C D) :=
  invoke old checked now branch (selectEq _ _ _ _ _ hit) le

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
