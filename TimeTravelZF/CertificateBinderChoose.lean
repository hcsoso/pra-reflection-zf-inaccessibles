import TimeTravelZF.CertificateBinderSupply

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.BinderCode
open Program Stopping Coding PRLogic
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Transfer
open ArithTransfer Rows
open Source.Quote (addr)
open Traversal (Rules)
open Aux.Union (tail)
variable {n m k : Nat} {Γ : Ctx} {A B : Signed.Formula} {f : Rules}
open Scan (cons)
open Scan.MP (fstNode sndNode)
open TreeScan.Travel.Inputs
open TupleCode (call first rest firstEval restEval predEval binaryEval)
open Pattern (eval consEval numeralEval)
open Traversal (choose select)
variable {d : Bool} {ρ : Fin n → Nat} {x y z : Term n} {s a b : Nat}
open AddressCode (ctxCode extend one oneEq quoted quotedValue cell cellEq label labelEq pairEq unpack unpackEq)
variable {C D : F} {u v : Tree} {w l r : Term n}

open Descend
open Der (openBoth)
open AddressCode (liftO liftN liftOEq liftNEq pack packValue witness witnessEq witnessN witnessNEq)
variable {Δ : Ctx} {t : Tree}
open F Relation
variable {i : Num}

def raiseO (a : Term n) := renameAt a .one .one
theorem raiseOEq (e : eval ρ x = formulaCode C) :
    eval ρ (raiseO x) = formulaCode (C.rename (ZF.up Nat.succ)) := by
  have h : RenameCode.index 0 1 = Nat.succ := by funext i; simp [RenameCode.index]
  rw [raiseO,renameEq e (Traversal.one _) (Traversal.one _),← RenameCode.indexUp,h]

def fetchRow (i : Num) (g l : Term n) :=
  let t := fixed (.row i 0)
  take t g l (supplyTerm i (cons (deny (exTerm t)) g))
theorem fetchRowEq (g : eval ρ x = ctxCode Γ)
    (e : eval ρ l = program (addr u (.row i 0 :: Γ.map F.lift))) :
    eval ρ (fetchRow i x l) = program (addr (rowTree i Γ u) Γ) :=
  takeEq (fixedEq _ _) g e (supplyEq i (extend (denyEq (exEq (fixedEq _ _))) g))

def pick (i : Num) (g l r : Term n) :=
  let a := fixed (represents i 0)
  let h := cons (fixed (.row i 0)) (liftO g)
  fetchRow i g (cut a h (keep (cons a h) (cons a (liftO g)) l) r)
theorem pickCode (g : eval ρ x = ctxCode Γ)
    (a : eval ρ l = program (addr u (represents i 0 :: Γ.map F.lift)))
    (b : eval ρ r = program (addr v ((represents i 0).neg :: .row i 0 :: Γ.map F.lift))) :
    eval ρ (pick i x l r) = program (addr (pickTree i Γ u v) Γ) := by
  have e := fixedEq ρ (represents i 0)
  have h := extend (fixedEq ρ (.row i 0)) (liftOEq g)
  exact fetchRowEq g (cutEq e h (keepEq (extend e h) (extend e (liftOEq g)) a) b)

def chooseObject (i : Num) (a g l r : Term n) :=
  pick i g (atZero (raiseO a) (cons (fixed (represents i 0)) (liftO g)) l) r
theorem chooseObjectEq (h : eval ρ x = formulaCode C) (g : eval ρ y = ctxCode Γ)
    (a : eval ρ l = program (addr u (C.neg :: represents i 0 :: Γ.map F.lift)))
    (b : eval ρ r = program (addr v ((represents i 0).neg :: .row i 0 :: Γ.map F.lift))) :
    eval ρ (chooseObject i x y l r) = program (addr (pickFor i C Γ u v) Γ) := by
  have a' : eval ρ l = program (addr u (((C.rename (ZF.up Nat.succ)).inst 0).neg ::
      represents i 0 :: Γ.map F.lift)) := by rw [Der.cancel]; exact a
  exact pickCode g (atZeroEq (raiseOEq h) (extend (fixedEq _ _) (liftOEq g)) a') b

def least (x : Term n) := renameAt (fixed (leastInductive 0)) .zero (.unary .succ x)
def inductivePart (x : Term n) := Term.unary .leftCode (rest (least x))
def otherPart (x : Term n) := Term.unary .rightCode (rest (least x))

theorem leastEq (h : eval ρ x = k) :
    eval ρ (least x) = formulaCode ((inductiveSet (k+1)).conj (smallPart (k+1))) := by
  rw [least,renameEq (fixedEq _ _) (Traversal.zero _)
    ((Traversal.succValue _ _).trans (congrArg Nat.succ h)),renameLeast]
  have e : RenameCode.index 0 (k+1) 0 = k+1 := by simp [RenameCode.index]
  rw [e]; rfl

theorem inductivePartEq (h : eval ρ x = k) :
    eval ρ (inductivePart x) = formulaCode (inductiveSet (k+1)) := by
  rw [inductivePart,GroupCode.unaryEval,TupleCode.call,eval_leftCode,restEval,leastEq h,
    formulaCode,sndNode,unpair_pair]
theorem otherPartEq (h : eval ρ x = k) :
    eval ρ (otherPart x) = formulaCode (smallPart (k+1)) := by
  rw [otherPart,GroupCode.unaryEval,TupleCode.call,eval_rightCode,restEval,leastEq h,
    formulaCode,sndNode,unpair_pair]

end TimeTravelZF.Arithmetic.Certificate.BinderCode