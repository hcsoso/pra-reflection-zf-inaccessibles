import TimeTravelZF.BoundarySupplyFirstShape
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

namespace Positive
open Theory.Compile Aux.Boundary
variable {body : Term n}

namespace FirstCut

def pairCommand : Program 3 := Inputs.Test.term (askPair .zero)

def pairEq (i v g : Term n) : Proof Δ (.eq (.ternary pairCommand i v g) (askPair .zero)) := by
  have e : (askPair .zero).subst (triple i v g) = askPair .zero := by
    simp only [askPair,Command.ticket,pair,Term.subst_binary,Term.subst_zero,Term.subst_one]
  rw [← e]
  exact Inputs.Test.termEq (triple i v g) _

def clock : Program 3 := Program.pred.apply₁ (Program.pred.apply₁ (.proj 0))
def choose (rest : Program 3) := Program.ifZero.apply₃ (Program.pred.apply₁ clock) pairCommand rest
def preludeCode (rest : Program 3) := Program.ifZero.apply₃ clock Ordinary.tick (choose rest)
def run (rest : Program 3) := driverFor (preludeCode rest)

def clockEq (i v g : Term n) :
    Proof Δ (.eq (.ternary clock (.unary .succ (.unary .succ i)) v g) i) := by
  let ys := triple (.unary .succ (.unary .succ i)) v g
  have a := (unaryComp (Δ := Δ) .pred (.proj 0) ys (.equation (.proj 0 ys))).eqTrans (predSucc _)
  exact (unaryComp .pred _ ys a).eqTrans (predSucc _)

def tick (rest : Program 3) (v g : Term n) :
    Proof Δ (.eq (.ternary (run rest) (.unary .succ .one) v g) (askDraw (Permanent.roof .zero))) := by
  let ys := triple (.unary .succ .one) v g
  exact (later (preludeCode rest) .zero v g).eqTrans
    ((ternaryComp .ifZero clock Ordinary.tick (choose rest) ys (clockEq .zero v g)
      (Ordinary.tickEq _ _ _) (.refl _)).eqTrans (zeroBranch _ _))

def atThird (rest : Program 3) (i v g : Term n) :
    let j := Term.unary .succ (.unary .succ (.unary .succ i))
    Proof Δ (.eq (.ternary (run rest) j v g)
      (.ternary .ifZero i (askPair .zero) (.ternary rest j v g))) := by
  let ys := triple (.unary .succ (.unary .succ (.unary .succ i))) v g
  have eq := clockEq (Δ := Δ) (.unary .succ i) v g
  have cut := (ternaryComp .ifZero clock Ordinary.tick (choose rest) ys eq (.refl _) (.refl _)).eqTrans
    (succBranch _ _ _)
  exact (later (preludeCode rest) (.unary .succ i) v g).eqTrans (cut.eqTrans
    (ternaryComp .ifZero _ pairCommand rest ys
      ((unaryComp .pred _ ys eq).eqTrans (predSucc _)) (pairEq _ _ _) (.refl _)))

def pairAt (rest : Program 3) (v g : Term n) :
    Proof Δ (.eq (.ternary (run rest) (.unary .succ (.unary .succ .one)) v g) (askPair .zero)) :=
  (atThird rest .zero v g).eqTrans (zeroBranch _ _)

def continueAt (rest : Program 3) (i v g : Term n) :
    let j := Term.unary .succ (.unary .succ (.unary .succ (.unary .succ i)))
    Proof Δ (.eq (.ternary (run rest) j v g) (.ternary rest j v g)) :=
  (atThird rest (.unary .succ i) v g).eqTrans (succBranch _ _ _)

end FirstCut
end Positive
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
