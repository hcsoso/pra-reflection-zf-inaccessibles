import TimeTravelZF.BoundarySupplyCut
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

def dispatchAt (k : Nat) (PC EnvCode Values fallback : Program 3) :=
  start k (route PC EnvCode Values fallback)

def cutReg (k : Nat) (PC EnvCode Values fallback : Program 3) (p : Term n) :=
  reg k (dispatchAt k PC EnvCode Values fallback) (SourceBudget.input k p) .one

def conditions (k : Nat) (PC EnvCode Values fallback : Program 3) (p : Term n)
    (idx : Nat) (term : Aux.Num) (depth nums : Nat) (Γ : Aux.Ctx) :=
  let g := SourceBudget.input k p
  let v := cutReg k PC EnvCode Values fallback p
  let pc := Term.ternary PC .one v g
  let w := Term.ternary EnvCode .one v g
  let xs := Term.ternary Values .one v g
  Formula.conj (.eq pc (code (site idx term depth nums Γ)))
    (.conj (Travel.Exit.selected (TreeScan.ctx pc) xs (tagTerm 4 (.numeral idx)) (tokenShape k))
      (Travel.slot (Env.obj w) (.numeral idx) (.numeral (k+2))))

def played (log : Term n) (k : Nat) (PC EnvCode Values fallback : Program 3) (p : Term n)
    (idx : Nat) (term : Aux.Num) :=
  let pol := dispatchAt k PC EnvCode Values fallback
  let g := SourceBudget.input k p
  let v := cutReg k PC EnvCode Values fallback p
  let pc := Term.ternary PC .one v g
  let w := Term.ternary EnvCode .one v g
  let xs := Term.ternary Values .one v g
  Formula.conj (Inputs.passes (check k pol) two g)
    (.conj ((reduction k pol (SourceBudget.fuel k)).legalAt p (amount two))
      (result k pol g .one (pad labels 5) w (.numeral idx) (val (num term))
        (Truth.value w term) (bankToken pc xs idx) log))

def play (log : Term n) (ok : Proof Δ (conditions k PC EnvCode Values fallback p idx term depth nums Γ)) :
    Proof Δ (played log k PC EnvCode Values fallback p idx term) := by
  let next := route PC EnvCode Values fallback
  let g := SourceBudget.input k p
  let v := cutReg k PC EnvCode Values fallback p
  let pc := Term.ternary PC .one v g
  let xs := Term.ternary Values .one v g
  let w := Term.ternary EnvCode .one v g
  have init := readyFirst (Δ := Δ) k next p
  have old := Proof.conjLeft (advanceSafe (beginSafe k (start k next) _ _) init)
  have token : Proof Δ (.eq (bankToken pc xs idx) (tokenShape k)) :=
    Travel.Exit.getEq (Proof.conjLeft (Proof.conjRight ok))
  have valid := atCut next p token (Proof.conjRight (Proof.conjRight ok))
  have pcEq : Proof Δ (.eq pc (code (site idx term depth nums Γ))) := .conjLeft ok
  have cmd := (continuation (Δ := Δ) k next g .zero).eqTrans (dispatch pcEq EnvCode Values fallback)
  have out := execute (term := term) log old cmd valid
  have tests : Proof Δ (Inputs.passes (check k (start k next)) two g) :=
    (Inputs.yes (give (Proof.conjLeft out))).eqTrans
      ((Inputs.yes (give init)).eqTrans (Inputs.empty _ _))
  exact .conjIntro tests (.conjIntro (legalFrom (atRoot tests)) out)

def playedInPRA (k : Nat) (PC EnvCode Values fallback : Program 3)
    (idx : Nat) (term : Aux.Num) (depth nums : Nat) (Γ : Aux.Ctx) : Proof (n := 0) []
    (.all (.all (.imp (conditions k PC EnvCode Values fallback (.var 0) idx term depth nums Γ)
      (played (.var 1) k PC EnvCode Values fallback (.var 0) idx term)))) :=
  .allIntro (.allIntro (.impIntro (play (.var 1) (.logical (.premise .zero)))))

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
