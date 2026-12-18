import TimeTravelZF.BoundarySupplyHigherBook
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

variable {reader rest : Program 3}

def program (reader rest : Program 3) := Positive.FirstCut.run (schedule reader rest)

def readMode (k : Nat) (driver op : Program 3) (g i : Term n) :=
  Term.ternary op (clockAt i) (regs k driver g (clockAt i)) g

def command₁ (h : Proof Δ (.eq (readMode k (program reader rest) reader g i) (pair .zero j))) :
    Proof Δ (.eq (inputAt k (program reader rest) g (clockAt i)) (askDraw (Permanent.roof j))) :=
  (continueAt (schedule reader rest) i _ _).eqTrans (selectDraw rest h)

def command₂ (h : Proof Δ (.eq (readMode k (program reader rest) reader g (.unary .succ i))
      (pair .one t))) :
    Proof Δ (.eq (inputAt k (program reader rest) g (.unary .succ (clockAt i)))
      (OrdinaryCall.request (Physical.note (TreeScan.rhs t)) (Physical.source (TreeScan.rhs t)))) :=
  (continueAt (schedule reader rest) (.unary .succ i) _ _).eqTrans (selectTrip rest h)

def result (k α υ α₀ υ₀ : Nat) (driver : Program 3) (g i q log L w x t u l A B c C D : Term n) :=
  let recvr := TreeScan.rhs t
  Formula.conj (inFrame k α₀ υ₀ driver g i recvr u)
    (roundTrip k α υ α₀ υ₀ driver g i q log L w (single (denial α υ))
      (single (TreeScan.rhs x)) (single recvr) recvr u l A B c C D)

def runPair (L : Term n)
    (old : Proof Δ (Inputs.passes (checkCode k (compile k (program reader rest))) (clockAt i) g))
    (now : Proof Δ (current k (compile k (program reader rest)) g (clockAt i)))
    (id₀ : Proof Δ (identityAt k (program reader rest) g (clockAt i)))
    (pair₀ : Proof Δ (atInstance k α υ (program reader rest) g (clockAt i) q log w x t))
    (link : Proof Δ (registration k (program reader rest) g (clockAt i)
      (Physical.note (TreeScan.rhs t)) u l A B c C D))
    (fuel : Proof Δ (nonzeroTerm (Frame.fuel (here k (program reader rest) g (clockAt i)).board)))
    (inside : Proof Δ (Frame.inside k (here k (program reader rest) g (clockAt i)).board
      (pt w (.numeral α)) (pt w (.numeral υ))))
    (first : Proof Δ (.eq (readMode k (program reader rest) reader g i) (pair .zero (pt w (.numeral υ)))))
    (second : Proof Δ (.eq (readMode k (program reader rest) reader g (.unary .succ i)) (pair .one t)))
    (le : Proof Δ (Internal.lower (here k (program reader rest) g (.unary .succ (clockAt i))).grade
      (Denials.rank (Physical.source (TreeScan.rhs t)))))
    (shape : Proof Δ (.eq (Physical.source (TreeScan.rhs t)) (formulaAt α₀ υ₀))) :
    Proof Δ (result k α υ α₀ υ₀ (program reader rest) g (clockAt i) q log L w x t u l A B c C D) :=
  verify L old id₀ (singletonRows pair₀) (lookupFirst _ _) (lookupFirst _ _) link
    (command₂ second) le shape (provide now (command₁ first) fuel inside)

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
