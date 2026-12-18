import TimeTravelZF.BoundaryMixedCommand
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

namespace Mixed

def machine (k : Nat) : Program 3 := Inputs.Test.term (update k (.var 0) (.var 1) (.var 2))

set_option maxHeartbeats 3000000 in
def machineEq (k : Nat) (a v z : Term n) :
    Proof Δ (.eq (.ternary (machine k) a v z) (update k a v z)) := by
  have eq : (update k (.var 0) (.var 1) (.var 2)).subst (triple a v z) = update k a v z := by
    simp only [update,Roofs.write,Series.Dynamic.pagesAt,Series.Dynamic.boardAt,Series.Dynamic.output,
      Permanent.run,runBatch,Series.Dynamic.batchCode,tl,encode,Insertion.issue,Insertion.row,Insertion.log,Insertion.board,
      Insertion.firstLog,Insertion.secondLog,Insertion.firstRoof,Insertion.base,Insertion.batch,
      Permanent.roof,Permanent.insert,level,Target.savedPage,afterBirth,enlarged,glue,arrows,
      insertLabel,roofLabel,Term.subst_one,config,decode,debit,charge,pointer,parts,companions,controls,
      chargedBody,Target.body,Target.pair,
      addMove,Source.cell,Action.tag,pair,fst,snd,Term.subst_binary,
      Term.subst_ternary,Term.subst_unary,Term.subst_zero,Term.subst]
    all_goals rfl
  rw [← eq]
  exact Inputs.Test.termEq (triple a v z) _

def tick (k : Nat) (policy : Program 3) : Program 3 :=
  (machine k).apply₃ (leftCode.apply₁ (.proj 2)) (.proj 1) policy
def runCode (k : Nat) (policy : Program 3) := Program.recNat (beginCode k) (tick k policy)
def reg (k : Nat) (policy : Program 3) (g i : Term n) := Term.binary (runCode k policy) i g
def action (k : Nat) (policy : Program 3) (g i : Term n) := Term.ternary policy i (reg k policy g i) g
def now (k : Nat) (policy : Program 3) (g i : Term n) := decode (reg k policy g i)
def enabled (k : Nat) (policy : Program 3) (g i : Term n) :=
  guard k (fst g) (reg k policy g i) (action k policy g i)

def startEq (k : Nat) (policy : Program 3) (g : Term n) :
    Proof Δ (.eq (reg k policy g .zero) (.binary (seed k) (fst g) (prior g))) := by
  let ys : Fin 1 → Term n := Fin.cases g Fin.elim0
  exact (recBase g _ _).eqTrans (binaryComp (seed k) .leftCode _ ys (.refl _)
    (unaryComp .leftCode .rightCode ys (.refl _)))

def succEq (k : Nat) (policy : Program 3) (g i : Term n) :
    Proof Δ (.eq (reg k policy g (.unary .succ i))
      (update k (fst g) (reg k policy g i) (action k policy g i))) := by
  let ys := triple i (reg k policy g i) g
  exact (recStep i g _ _).eqTrans ((ternaryComp (machine k) _ (.proj 1) policy ys
    (unaryComp .leftCode (.proj 2) ys (.equation (.proj 2 ys))) (.equation (.proj 1 ys)) (.refl _)).eqTrans
    (machineEq _ _ _ _))

def schema (k : Nat) (policy : Program 3) : Formula 2 := enabled k policy (.var 1) (.var 0)
def check (k : Nat) (policy : Program 3) := Inputs.Test.code (schema k policy)

theorem guardFree (k : Nat) (policy : Program 3) : QuantifierFree (schema k policy) := by
  repeat first | apply QuantifierFree.imp | apply QuantifierFree.conj |
    apply QuantifierFree.eq | apply QuantifierFree.falsum

set_option maxHeartbeats 1600000 in
theorem guardInst (k : Nat) (policy : Program 3) (g i : Term n) :
    (schema k policy).subst (args i g) = enabled k policy g i := by
  simp only [schema,enabled,guard,Batch.guard,Insertion.allowed,level,debit,charge,pointer,parts,allowed,Frame.fuel,controls,inBoard,width,action,reg,config,
    commandGuard,drawOptions,numberSubst,drawGuard,resetGuard,travelGuard,opcode,grade,
    raw,decode,chargedBody,Target.body,Target.board,Target.pair,Permanent.tag,companions,
    mem,Return.ordinary,Return.tick,Return.history,Return.credit,Return.same,Travel.slot,
    Internal.lower,pair,fst,snd,nonzeroTerm,Formula.neg,Formula.subst,Term.subst_binary,
    Term.subst_unary,Term.subst_ternary,Term.subst_zero,Term.subst_one,Term.subst]
  all_goals rfl

def read (ok : Proof Δ (Inputs.ok (check k policy) i g)) :
    Proof Δ (enabled k policy g i) := by
  rw [← guardInst]
  exact (Inputs.Test.correct (args i g) (guardFree _ _)).take ok

def give (h : Proof Δ (enabled k policy g i)) :
    Proof Δ (Inputs.ok (check k policy) i g) := by
  rw [← guardInst] at h
  exact (Inputs.Test.correct (args i g) (guardFree _ _)).give h

def active (k : Nat) (policy : Program 3) (g i : Term n) :=
  safe k (header g) (now k policy g i)

def advanceSafe (old : Proof Δ (active k policy g i)) (ok : Proof Δ (enabled k policy g i)) :
    Proof Δ (done k (header g) (now k policy g i) (now k policy g (.unary .succ i))) :=
  advanceWord (succEq _ _ _ _) ok old

def beginSafe (k : Nat) (policy : Program 3) (c a : Term n) :
    Proof Δ (active k policy (root k c a) .zero) := by
  let g := root k c a
  have pre := incomingRoot (Δ := Δ) k c a
  have step := Series.runEq (.conjLeft pre) (.conjLeft (.conjRight pre)) 3
  have params := Proof.conjRight (Proof.conjRight pre)
  have rows := decodeEq ((startEq (Δ := Δ) k policy g).eqTrans (seedEq _ _ _))
  exact .conjIntro (transfer (src := seedRow k g (prior g)) rows
    (.conjIntro step (Reserve.pack (Reserve.initial (header g).budget (header g).archive
      (header g).height (.conjLeft params) (.conjRight params)))))
    (Identity.matched (src := seedRow k g (prior g)) rows
      (Identity.roofs _ _ (validRoot _ _ _) 4))
end Mixed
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
