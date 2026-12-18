import TimeTravelZF.BoundaryRowPlayed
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

def site (idx : Nat) (term : Aux.Num) (depth nums : Nat) (Γ : Aux.Ctx) : Site :=
  ⟨.bankSupply idx term, depth, nums, Γ⟩

def instruction (atPC : Proof Δ (.eq pc (code (site idx term depth nums Γ)))) :
    Proof Δ (.eq (TreeScan.instr pc)
      (tagTerm 23 (pair (.numeral idx) (val (num term))))) := by
  have key := Library.Encode.join (numeralEquation (Δ := Δ) Library.Encode.args idx)
    (Library.Encode.ident (num term))
  have raw := atPC.eqTrans (Library.Encode.cell 0 (Library.Encode.tag 23 key)
    (Library.Encode.ident (Source.Quote.contextP Γ)) Library.Encode.zero Library.Encode.zero)
  have header := (mapOne .leftCode (mapOne .pred raw)).eqTrans (headEq _ _)
  exact leftField (rightField header)

def token (pc xs : Term n) := Bank.tokenAt (TreeScan.ctx pc) xs (fst (argument pc))
def value (pc w : Term n) := Term.binary numberAt w (snd (argument pc))
def command (pc w xs : Term n) := request (Bank.base (token pc xs)) (value pc w)

def readArgument (atPC : Proof Δ (.eq pc (code (site idx term depth nums Γ)))) :
    Proof Δ (.eq (argument pc) (pair (.numeral idx) (val (num term)))) :=
  (Ledger.tailEqOf (instruction atPC)).eqTrans (Script.Scan.tailEq _ _)

def readToken (xs : Term n) (atPC : Proof Δ (.eq pc (code (site idx term depth nums Γ)))) :
    Proof Δ (.eq (token pc xs) (Bank.tokenAt (TreeScan.ctx pc) xs (.numeral idx))) :=
  mapThree _ (.refl _) (.refl _) (mapTwo .nodeCode (.refl _) (leftField (readArgument atPC)))

def readValue (w : Term n) (atPC : Proof Δ (.eq pc (code (site idx term depth nums Γ)))) :
    Proof Δ (.eq (value pc w) (.binary numberAt w (val (num term)))) :=
  mapTwo numberAt (.refl _) (rightField (readArgument atPC))

def codeOf : Program 3 := Inputs.Test.term (command (.var 0) (.var 1) (.var 2))

def codeEq (pc w xs : Term n) : Proof Δ (.eq (.ternary codeOf pc w xs) (command pc w xs)) := by
  have eq : (command (.var 0) (.var 1) (.var 2)).subst (triple pc w xs) = command pc w xs := by
    simp only [command,request,Bank.base,token,value,Bank.tokenAt,Travel.Exit.get,tagTerm,TreeScan.ctx,
      argument,TreeScan.instr,TreeScan.fields,hd,tl,pair,fst,snd,numberSubst,Term.subst_binary,
      Term.subst_ternary,Term.subst_unary,Term.subst_one,Term.subst]
    all_goals rfl
  rw [← eq]
  exact Inputs.Test.termEq (triple pc w xs) _

def isSupply (pc : Term n) := Formula.eq (hd (TreeScan.instr pc)) (.numeral 23)
def test : Program 1 := Inputs.Test.code (isSupply (.var 0))
theorem free : QuantifierFree (isSupply (.var 0 : Term 1)) := .eq _ _
theorem inst (pc : Term n) :
    (isSupply (.var 0)).subst (Fin.cases pc Fin.elim0) = isSupply pc := by
  simp only [isSupply,TreeScan.instr,TreeScan.fields,hd,numberSubst,Formula.subst,
    Term.subst_unary,Term.subst]
  rfl

def hit (atPC : Proof Δ (.eq pc (code (site idx term depth nums Γ)))) :
    Proof Δ (.eq (.unary test pc) .one) := by
  have yes : Proof Δ (isSupply pc) := (Ledger.headEqOf (instruction atPC)).eqTrans (headEq _ _)
  rw [← inst] at yes
  exact (Inputs.Test.correct _ free).give yes

def route (PC EnvCode Values fallback : Program 3) : Program 3 :=
  ifOne (test.apply₁ PC) (codeOf.apply₃ PC EnvCode Values) fallback

def miss (absent : Proof Δ (isSupply (.ternary PC i v g)).neg) (EnvCode Values fallback : Program 3) :
    Proof Δ (.eq (.ternary (route PC EnvCode Values fallback) i v g) (.ternary fallback i v g)) := by
  let ys := triple i v g
  refine Orient.selectNo (xs := ys) (.impIntro ?_) (.refl _)
  have eq := unaryComp (Δ := Δ) test PC ys (.refl _)
  let A := Formula.eq (.app (test.apply₁ PC) ys) .one
  have yes : Proof (A :: Δ) (.eq (.unary test (.ternary PC i v g)) .one) :=
    (PRA.under A eq.symmEq).eqTrans assumeEq
  have found := (Inputs.Test.correct (Fin.cases (.ternary PC i v g) Fin.elim0) free).take yes
  rw [inst] at found
  exact .impElim (PRA.under _ absent) found

def emit (atPC : Proof Δ (.eq (.ternary PC i v g) (code (site idx term depth nums Γ))))
    (EnvCode Values fallback : Program 3) :
    Proof Δ (.eq (.ternary (route PC EnvCode Values fallback) i v g)
      (command (.ternary PC i v g) (.ternary EnvCode i v g) (.ternary Values i v g))) := by
  let ys := triple i v g
  exact Orient.selectYes ((unaryComp test PC ys (.refl _)).eqTrans (hit atPC))
    ((ternaryComp codeOf PC EnvCode Values ys (.refl _) (.refl _) (.refl _)).eqTrans (codeEq _ _ _))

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
