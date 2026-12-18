import TimeTravelZF.BoundarySupplyRoofInvocation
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

def formulaAt (α υ : Nat) : Term n :=
  tagTerm 10 (val (Source.Quote.form (higherBody α υ)))

def answerAt (y : Term n) :=
  let d := tagTerm 0 (.zero : Term n)
  let key := tagTerm 1 (TreeScan.push y .zero)
  tagTerm 3 (pair y (evidencePair d (evidencePair key d)))

def certificate (α υ : Nat) (w y : Term n) :=
  let v := Env.extended false w y
  let d := tagTerm 0 (.zero : Term n)
  let key := tagTerm 1 (TreeScan.push y .zero)
  let upper := joinCode 2 (.zero : Term n) (.numeral (υ+1))
  let middle := tagTerm 3 (.zero : Term n)
  let bottom := joinCode 2 (.numeral (α+1) : Term n) .zero
  let rhs := pairProof v middle bottom key d (atom v middle key) (atom v bottom d)
  let body := pairProof v upper (joinCode 9 middle bottom) d (evidencePair key d)
    (atom v upper d) rhs
  let F := tagTerm 10 (joinCode 9 upper (joinCode 9 middle bottom))
  TreeScan.node (Cert.header F (answerAt y) w .zero) body .zero

def bodyCode (α υ : Nat) :
    Proof Δ (.eq (val (Source.Quote.form (higherBody α υ)))
      (joinCode 9 (joinCode 2 .zero (.numeral (υ+1)))
        (joinCode 9 (tagTerm 3 .zero) (joinCode 2 (.numeral (α+1)) .zero)))) :=
  Library.Encode.tag 9 (Library.Encode.join
    (Library.Encode.tag 2 (Library.Encode.join (numeralEquation Library.Encode.args 0)
      (numeralEquation Library.Encode.args (υ+1))))
    (Library.Encode.tag 9 (Library.Encode.join
      (Library.Encode.tag 3 (numeralEquation Library.Encode.args 0))
      (Library.Encode.tag 2 (Library.Encode.join (numeralEquation Library.Encode.args (α+1))
        (numeralEquation Library.Encode.args 0))))))

def checked (α υ : Nat) (N p log w : Term n) (self : Proof Δ (agrees s y y)) :
    Proof Δ (ProofTree.valid N p s log w (formulaAt α υ) (answerAt y) (certificate α υ w y)) :=
  ProofTree.relabel (.refl _) (mapTwo .nodeCode (.refl _) (bodyCode α υ).symmEq) (.refl _)
    (packObject .zero .zero self (ProofTree.combine .zero (plain (q := 2) (by decide))
      (ProofTree.combine .zero (plain (q := 3) (by decide)) (plain (q := 2) (by decide)))))

def freshSelf (out : Proof Δ (effect k driver g i z j)) :
    let later := here k driver g (.unary .succ i)
    let y := width k (here k driver g i).board
    Proof Δ (agrees (snapshot k later.log later.board) y y) := by
  let later := here k driver g (.unary .succ i)
  let y := width k (here k driver g i).board
  have step := Proof.conjLeft out
  have eq := Proof.conjRight (.conjRight (.conjRight (.conjRight step)))
  have len := Proof.conjLeft (.conjRight (.conjRight out))
  have bound : Proof Δ (inBoard k later.board y) :=
    replaceBound len.symmEq (.refl _) (withinSelf _)
  exact Color.Checked.read (afterDiagonal (archive k later.log) eq)
    (Prefix.Check.live _ bound)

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
