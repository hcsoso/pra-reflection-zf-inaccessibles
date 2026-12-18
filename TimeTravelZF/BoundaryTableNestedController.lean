import TimeTravelZF.BoundaryTableNestedInsertion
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

namespace TableCopy

namespace Nested
open Track.Batch (baseAt packet images)
open Annotation (consEq)
variable {bound v₀ : Term n}

open Track.Batch (Directed)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (riseSaved)
variable {dst : Term n}

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (carryAgreement)
open Copy
namespace Shelf
open ProofTree.Context (owner equalEnv)
open Parametric.Checked (give take)
variable {Y Z : Term n} {src₀ dst₀ : Row n}

namespace Fresh
variable {shelf : Term n}
open Lowering

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.Positive.FirstCut (pairCommand pairEq)
variable {init : Program 1} {rest decide : Program 3} {one : Bool}

namespace Dispatch

namespace Decode
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (proofValue)

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutWidth)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control renaming recover → recoverCurrent
variable {scanner : Program 3}

namespace SourceLog

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutGrade)

namespace Schedule

namespace Controller
variable {emit : Program 3}

/-- The policy and continuation both evaluate the same mixed ticket.
The continuation receives both register values, including after a batch. -/
def updateReg (k : Nat) (emit : Program 3) :=
  (Batch.Mixed.machine k).apply₃ (Program.leftCode.apply₁ (.proj 2)) regPart emit

def resume (k : Nat) (emit decide : Program 3) :=
  decide.apply₃ (Program.pairCode.apply₂ (.proj 0) regPart)
    (Program.pairCode.apply₂ (updateReg k emit) queuePart) (.proj 2)

def tick (k : Nat) (emit decide : Program 3) :=
  Program.pairCode.apply₂ (updateReg k emit) (resume k emit decide)

def program (k : Nat) (init : Program 1) (emit decide : Program 3) :=
  Program.recNat (seedPair k init) (tick k emit decide)

def run (k : Nat) (init : Program 1) (emit decide : Program 3) (g i : Term n) :=
  Term.binary (program k init emit decide) i g

def strategy (k : Nat) (init : Program 1) (emit decide : Program 3) :=
  emit.apply₃ (.proj 0 : Program 3) ((program k init emit decide).apply₂ (.proj 0) (.proj 2)) (.proj 2)

def saved (k : Nat) (init : Program 1) (emit decide : Program 3) (g i : Term n) :=
  snd (run k init emit decide g i)

def agrees (k : Nat) (init : Program 1) (emit decide : Program 3) (g i : Term n) :=
  Formula.eq (run k init emit decide g i)
    (pair (Batch.Mixed.reg k (strategy k init emit decide) g i) (saved k init emit decide g i))

def start (k : Nat) (init : Program 1) (emit decide : Program 3) (g : Term n) :
    Proof Δ (.eq (run k init emit decide g .zero)
      (pair (Batch.Mixed.reg k (strategy k init emit decide) g .zero) (.unary init g))) := by
  let args : Fin 1 → Term n := Fin.cases g Fin.elim0
  have reg := recBase (Δ := Δ) g (Generate.beginCode k)
    (Batch.Mixed.tick k (strategy k init emit decide))
  exact (recBase g _ _).eqTrans
    (binaryComp .pairCode (Generate.beginCode k) init args reg.symmEq (.refl _))

def issued (k : Nat) (init : Program 1) (emit decide : Program 3) (g i : Term n) :
    Proof Δ (.eq (Batch.Mixed.action k (strategy k init emit decide) g i)
      (.ternary emit i (run k init emit decide g i) g)) := by
  let ys := Generate.triple i (Batch.Mixed.reg k (strategy k init emit decide) g i) g
  exact ternaryComp emit (.proj 0) _ (.proj 2) ys (.equation (.proj 0 ys))
    (binaryComp (program k init emit decide) (.proj 0) (.proj 2) ys
      (.equation (.proj 0 ys)) (.equation (.proj 2 ys))) (.equation (.proj 2 ys))

def nextReg (e : Proof Δ (agrees k init emit decide g i)) :
    Proof Δ (.eq (.ternary (updateReg k emit) i (run k init emit decide g i) g)
      (Batch.Mixed.reg k (strategy k init emit decide) g (.unary .succ i))) := by
  let ys := Generate.triple i (run k init emit decide g i) g
  exact (ternaryComp (Batch.Mixed.machine k) _ regPart emit ys
    (unaryComp .leftCode (.proj 2) ys (.equation (.proj 2 ys))) (regEq i g e)
    (issued _ _ _ _ _ _).symmEq).eqTrans ((Batch.Mixed.machineEq _ _ _ _).eqTrans
      (Batch.Mixed.succEq _ _ _ _).symmEq)

def step (e : Proof Δ (agrees k init emit decide g i)) :
    let v := Batch.Mixed.reg k (strategy k init emit decide) g
    Proof Δ (.eq (run k init emit decide g (.unary .succ i))
      (pair (v (.unary .succ i)) (.ternary decide (pair i (v i))
        (pair (v (.unary .succ i)) (saved k init emit decide g i)) g))) := by
  let ys := Generate.triple i (run k init emit decide g i) g
  have reg := nextReg e
  exact (recStep i g (seedPair k init) (tick k emit decide)).eqTrans
    (binaryComp .pairCode (updateReg k emit) (resume k emit decide) ys reg
      (ternaryComp decide _ _ (.proj 2) ys
        (binaryComp .pairCode (.proj 0) regPart ys (.equation (.proj 0 ys)) (regEq i g e))
        (binaryComp .pairCode (updateReg k emit) queuePart ys reg (queueEq i g e))
        (.equation (.proj 2 ys))))

def pack (e : Proof Δ (.eq x (pair y z))) : Proof Δ (.eq x (pair y (snd x))) :=
  e.eqTrans (mapTwo .pairCode (.refl _) (rightField e).symmEq)

theorem agreesSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (init : Program 1)
    (emit decide : Program 3) (g i : Term n) :
    (agrees k init emit decide g i).subst σ =
      agrees k init emit decide (g.subst σ) (i.subst σ) := by
  simp only [agrees,run,Batch.Mixed.reg,saved,pair,snd,Formula.subst,Term.subst_binary,Term.subst_unary]

def sync (k : Nat) (init : Program 1) (emit decide : Program 3) (g i : Term n) :
    Proof Δ (agrees k init emit decide g i) := by
  let claim := agrees k init emit decide (rise g) (.var 0)
  have all : Proof Δ (.all claim) := by
    refine .induction claim (.eq _ _) ?_ ?_
    · simp only [claim,Formula.instantiate,agreesSubst,dropRise,Term.subst,Fin.cases_zero]
      exact pack (start k init emit decide g)
    · simp only [claim,atSuccessor,agreesSubst,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (pack (step (.logical (.premise .zero))))
  simpa only [claim,Formula.instantiate,agreesSubst,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim i all

def output (h : Proof Δ (.eq (saved k init emit decide g i) x)) :
    let policy := strategy k init emit decide
    let v := Batch.Mixed.reg k policy g
    Proof Δ (.conj (.eq (Batch.Mixed.action k policy g i) (.ternary emit i (pair (v i) x) g))
      (.eq (saved k init emit decide g (.unary .succ i))
        (.ternary decide (pair i (v i)) (pair (v (.unary .succ i)) x) g))) := by
  have e := sync (Δ := Δ) k init emit decide g i
  exact .conjIntro ((issued _ _ _ _ _ _).eqTrans
    (mapThree emit (.refl _) (e.eqTrans (mapTwo .pairCode (.refl _) h)) (.refl _)))
    ((rightField (step e)).eqTrans
      (mapThree decide (.refl _) (mapTwo .pairCode (.refl _) h) (.refl _)))

def syncInPRA (k : Nat) (init : Program 1) (emit decide : Program 3) :
    Proof (n := 0) [] (.all (.all (agrees k init emit decide (.var 1) (.var 0)))) :=
  .allIntro (.allIntro (sync _ _ _ _ _ _))

end Controller

end Schedule

end SourceLog

end Decode

end Dispatch

end Fresh
end Shelf
end Nested

end TableCopy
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
