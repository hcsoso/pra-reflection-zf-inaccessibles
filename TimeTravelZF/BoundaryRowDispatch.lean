import TimeTravelZF.BoundaryRowReduction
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

def standardGuard (k : Nat) (a v z : Term n) :=
  commandGuard k (config a) (decode v) (raw z) z

set_option maxHeartbeats 1600000 in
theorem standardSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (a v z : Term n) :
    (standardGuard k a v z).subst σ = standardGuard k (a.subst σ) (v.subst σ) (z.subst σ) := by
  simp only [standardGuard,config,commandGuard,drawOptions,numberSubst,drawGuard,resetGuard,
    travelGuard,opcode,grade,raw,decode,chargedBody,Target.body,Target.board,Target.pair,Permanent.tag,
    companions,mem,Return.ordinary,Return.tick,Return.history,Return.credit,Return.same,Travel.slot,
    Internal.lower,pair,fst,snd,nonzeroTerm,Formula.neg,Formula.subst,Term.subst_binary,
    Term.subst_unary,Term.subst_ternary,Term.subst_zero,Term.subst_one]

def normalOK (source : Proof Δ (.eq v w)) (cmd : Proof Δ (.eq z (ordinary t)))
    (ok : Proof Δ (standardGuard k a w t)) : Proof Δ (guard k a v z) := by
  let P := standardGuard k (rise a) (.var 0) (rise t)
  have first (x : Term n) : P.instantiate x = standardGuard k a x t := by
    simp only [P,Formula.instantiate,standardSubst,dropRise,Term.subst,Fin.cases_zero]
  have now : Proof Δ (standardGuard k a v t) := by
    rw [← first]
    exact .replace P source.symmEq (by rw [first]; exact ok)
  let Q := standardGuard k (rise a) (rise v) (.var 0)
  have last (x : Term n) : Q.instantiate x = standardGuard k a v x := by
    simp only [Q,Formula.instantiate,standardSubst,dropRise,Term.subst,Fin.cases_zero]
  have final : Proof Δ (standardGuard k a v (snd z)) := by
    rw [← last]
    exact .replace Q (rightField cmd).symmEq (by rw [last]; exact now)
  exact .conjIntro (.impIntro (PRA.under _ final)) (Generate.miss (leftField cmd))

def normalEq (source : Proof Δ (.eq v w)) (cmd : Proof Δ (.eq z (ordinary t))) (k : Nat) (a : Term n) :
    Proof Δ (.eq (update k a v z) (.ternary (updateCode k) a w t)) :=
  (mapThree .ifZero (leftField cmd) (mapThree (updateCode k) (.refl a) source (rightField cmd))
    (.refl _)).eqTrans (zeroBranch _ _)

def rowOK (cmd : Proof Δ (.eq z (request x i))) (ok : Proof Δ (allowed k src x))
    (a v : Term n) (srcEq : src = decode v) : Proof Δ (guard k a v z) := by
  subst src
  have op := leftField cmd
  have base := leftField (rightField cmd)
  have h := replaceBound (.refl _) (mapOne .succ base.symmEq) (Proof.conjRight ok)
  refine .conjIntro (.impIntro (.absurd ?_)) (Generate.skip (.conjIntro (.conjLeft ok) h))
  exact .impElim (.succNotZero .zero) ((PRA.under _ op.symmEq).eqTrans assumeEq)

def batchEq (eq : Proof Δ (.eq x y)) (index : Proof Δ (.eq i j)) (k : Nat) (b : Term n) :
    Proof Δ (.eq (batchCode k b x i) (batchCode k b y j)) :=
  mapThree Zero.PR.insCode (mapOne .succ index) eq (.refl _)

def writeEq (k : Nat) (cfg : Header n) (src : Row n)
    (eq : Proof Δ (.eq x y)) (index : Proof Δ (.eq i j)) :
    Proof Δ (.eq (encode (write k cfg src x i)) (encode (write k cfg src y j))) := by
  have batch := batchEq eq index k (debit src.board)
  have out := mapTwo (Machine.batchFold k) batch (.refl (pair cfg.budget (pair src.log (debit src.board))))
  have state := mapOne .rightCode (mapOne .pred out)
  have tape := mapTwo (game k).snoc (.refl src.tape) (mapTwo .nodeCode (.refl Action.draw.tag) batch)
  exact mapTwo .pairCode (mapTwo .pairCode
    (mapTwo .pairCode (mapOne .leftCode state) (mapOne .rightCode state)) (.refl _))
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) tape)))

def rowEq (cmd : Proof Δ (.eq z (request x i))) (k : Nat) (a v : Term n) :
    Proof Δ (.eq (update k a v z) (encode (write k (config a) (decode v) x i))) :=
  (mapThree .ifZero (leftField cmd) (.refl _)
    (writeEq _ _ _ (leftField (rightField cmd)) (rightField (rightField cmd)))).eqTrans
    (succBranch _ _ _)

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
