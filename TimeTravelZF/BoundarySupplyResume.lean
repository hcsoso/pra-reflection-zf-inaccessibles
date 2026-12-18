import TimeTravelZF.BoundarySupplyTrip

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

variable {readTree gradeAt : Program 1}

def targetCode : Program 1 := Inputs.Test.term (target (.var 0))

def targetEq (x : Term n) : Proof Δ (.eq (.unary targetCode x) (target x)) := by
  have h := Inputs.Test.termEq (Δ := Δ) (Fin.cases x Fin.elim0) (target (.var 0))
  simp only [target,firstDot,secondDot,original,note,Cert.pointer,Cert.details,Track.Batch.noteAt,
    Annotation.keyDot,Annotation.markDot,Annotation.origin,addr,fst,snd,hd,pair,
    Term.subst_binary,Term.subst_unary,Term.subst] at h
  exact h

def resumeCode (k : Nat) (readTree gradeAt : Program 1) : Program 3 :=
  pairCode.apply₂ (.zero 3) ((travelCode k).apply₃ (.proj 1)
    (targetCode.apply₁ (readTree.apply₁ (.proj 2))) (gradeAt.apply₁ (.proj 2)))

def resumeEq (k : Nat) (readTree gradeAt : Program 1) (i v g : Term n) :
    Proof Δ (.eq (.ternary (resumeCode k readTree gradeAt) i v g)
      (word k (decode v) (.unary readTree g) (.unary gradeAt g))) := by
  let ys := triple i v g
  have arg : Proof Δ (.eq (.app (.proj 2) ys) g) := .equation (.proj 2 ys)
  have dst := (unaryComp targetCode _ ys (unaryComp readTree _ ys arg)).eqTrans (targetEq _)
  exact binaryComp .pairCode _ _ ys (.equation (.zero ys))
    ((ternaryComp (travelCode k) _ _ _ ys (.equation (.proj 1 ys)) dst (unaryComp gradeAt _ ys arg)).eqTrans
      (travelCodeEq _ _ _ _))

def once (term : Aux.Num) (Γ : Aux.Ctx) : Program 3 :=
  Program.ifZero.apply₃ (Program.pred.apply₁ (.proj 0)) (Leaf.address term Γ) (.zero 3)

def opened (term : Aux.Num) (Γ : Aux.Ctx) (v g : Term n) :
    Proof Δ (.eq (.ternary (once term Γ) .one v g)
      (code (site 0 term 1 (Aux.width term) (Leaf.context term Γ)))) := by
  let ys := triple (.one : Term n) v g
  exact takeZero _ _ _ ys
    ((unaryComp .pred (.proj 0) ys (.equation (.proj 0 ys))).eqTrans (predSucc .zero))
    (binaryComp (Source.Quote.addr (.bankSupply 0 term) (Leaf.context term Γ)) (.zero 3) (.zero 3)
      ys (.equation (.zero ys)) (.equation (.zero ys)))

def closed (term : Aux.Num) (Γ : Aux.Ctx) (v g : Term n) :
    Proof Δ (isSupply (.ternary (once term Γ) two v g)).neg := by
  let ys := triple (two : Term n) v g
  have zero : Proof Δ (.eq (.ternary (once term Γ) two v g) .zero) :=
    takeSucc _ _ _ ys
      ((unaryComp .pred (.proj 0) ys (.equation (.proj 0 ys))).eqTrans (predSucc .one))
      (.equation (.zero ys))
  have head := (Ledger.headEqOf zero).eqTrans ((mapOne .leftCode predZero).eqTrans leftZero)
  have instr := (mapOne .leftCode ((mapOne .rightCode head).eqTrans Target.rightZero)).eqTrans leftZero
  have tag := (Ledger.headEqOf instr).eqTrans ((mapOne .leftCode predZero).eqTrans leftZero)
  exact .impIntro (.impElim (Travel.Anchor.distinct 0 23 (by decide))
    ((PRA.under _ tag.symmEq).eqTrans (.logical (.premise .zero))))

def run (k : Nat) (term : Aux.Num) (Γ : Aux.Ctx) (env denial tail : Program 3)
    (readTree gradeAt : Program 1) :=
  dispatchAt k (once term Γ) (Leaf.environment k env) (Leaf.entries k denial tail)
    (resumeCode k readTree gradeAt)

def second (k : Nat) (term : Aux.Num) (Γ : Aux.Ctx) (env denial tail : Program 3)
    (readTree gradeAt : Program 1) (g : Term n) :
    let pol := run k term Γ env denial tail readTree gradeAt
    Proof Δ (.eq (action k pol g two) (word k (now k pol g two)
      (.unary readTree g) (.unary gradeAt g))) := by
  let ec := Leaf.environment k env
  let vc := Leaf.entries k denial tail
  let rest := resumeCode k readTree gradeAt
  let next := route (once term Γ) ec vc rest
  let v := reg k (start k next) g two
  exact (continuation k next g .one).eqTrans
    ((miss (closed term Γ v g) ec vc rest).eqTrans (resumeEq _ _ _ _ _ _))

def ready (k : Nat) (term : Aux.Num) (Γ : Aux.Ctx) (env denial tail : Program 3)
    (readTree gradeAt : Program 1) (p : Term n) :
    Proof Δ (conditions k (once term Γ) (Leaf.environment k env) (Leaf.entries k denial tail)
      (resumeCode k readTree gradeAt) p 0 term 1 (Aux.width term) (Leaf.context term Γ)) := by
  let g := SourceBudget.input k p
  let v := reg k (run k term Γ env denial tail readTree gradeAt) g .one
  let ys := triple (.one : Term n) v g
  have atPC := opened (Δ := Δ) term Γ v g
  have frame := binaryComp (Δ := Δ) (extendFrame false) env (constNat 3 (k+2)) ys
    (.refl _) (numeralEquation ys (k+2))
  have objs := (mapOne .leftCode (mapOne bindings frame)).eqTrans
    (Proof.conjLeft (Env.extendEq false (.ternary env .one v g) (.numeral (k+2))))
  exact .conjIntro atPC (.conjIntro
    ((mapTwo Lists.lookup (Leaf.entriesEq k denial tail v g) (.refl _)).eqTrans
      (Leaf.selectBank atPC _ _))
    ((mapTwo Lists.lookup objs (.refl .zero)).eqTrans (lookupFirst _ _)))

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
