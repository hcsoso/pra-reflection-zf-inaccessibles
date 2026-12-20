import TimeTravelZF.CertificateBinderCells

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

def renameAt (a d i : Term n) := Term.ternary RenameCode.rename a d i
theorem renameEq (h : eval ρ x = formulaCode C) (e : eval ρ y = a) (j : eval ρ z = b) :
    eval ρ (renameAt x y z) = formulaCode (C.rename (RenameCode.index a b)) := by
  rw [renameAt,ObjectCode.ternaryEval,h,e,j]
  exact RenameCode.correct C a b
def member (i : Term n) := renameAt (.numeral (formulaCode (belongsAt 0 1))) .one i
theorem memberEq (h : eval ρ x = k) :
    eval ρ (member x) = formulaCode (belongsAt 0 (k+1)) := by
  rw [member,renameEq (numeralEval _ _) (Traversal.one _) h,Agreement.renameBelongs]
  have e : RenameCode.index 1 k 1 = k+1 := by simp [RenameCode.index,Nat.add_comm]
  rw [e]; rfl

def raiseN (a : Term n) :=
  Term.binary (Indexed.scan (LiftNumber.stepFor LiftNumber.numP)) a .one
theorem raiseNEq (h : eval ρ x = formulaCode C) :
    eval ρ (raiseN x) = formulaCode (C.substN (under nextVar)) := by
  have e : LiftNumber.bump 0 = nextVar := by funext i; simp [LiftNumber.bump,nextVar]
  rw [raiseN,binaryEval,h,Traversal.one,← e,LiftNumber.next]
  exact LiftNumber.formEq C 1

def request (a g h l : Term n) :=
  one 9 (AddressCode.pair (quoted (raiseN a)) (.numeral (program (Source.Quote.num (.var 0)))))
    g (keep (cons (deny a) g) h l)
theorem requestEq (a : eval ρ x = formulaCode C) (g : eval ρ y = ctxCode Γ)
    (h : eval ρ z = ctxCode Δ) (e : eval ρ l = program (addr u Δ)) :
    eval ρ (request x y z l) = program (addr (ask C Δ u) Γ) := by
  have q := keepEq (extend (denyEq a) g) h e
  have q' : eval ρ (keep (cons (deny x) y) z l) = program (addr (.keep Δ u)
      (((C.substN (under nextVar)).instN (.var 0)).neg :: Γ)) := by rw [cancelN]; exact q
  exact oneEq 9 (pairEq (quotedValue (raiseNEq a)) (numeralEval _ _)) g q'

def actual (x : Term n) := view (flag x) (.unary .succ (widthAt x)) (arg x)
def denied (x : Term n) := view (reverseFlag x) (.unary .succ (widthAt x)) (arg x)

theorem actualEq (h : eval ρ x = state d k (.ex A) Γ) :
    eval ρ (actual x) = formulaCode (side d (k+1) A) :=
  viewEq (flagEq h) ((Traversal.succValue _ _).trans (congrArg Nat.succ (widthEq h))) (argEx h)
theorem deniedEq (h : eval ρ x = state d k (.ex A) Γ) :
    eval ρ (denied x) = formulaCode (side (!d) (k+1) A) :=
  viewEq (reverseEq h) ((Traversal.succValue _ _).trans (congrArg Nat.succ (widthEq h))) (argEx h)

def exposed (x : Term n) := double (member (widthAt x)) (actual x) (liftO (localCtx x))
def reading (x l r : Term n) :=
  expose (member (widthAt x)) (actual x) (localCtx x)
    (mark (exposed x) (request (denied x) (marked (exposed x)) (inside x) l) r)

theorem exposedEq (h : eval ρ x = state false k (.ex A) Γ) :
    eval ρ (exposed x) = ctxCode (openedCtx k A Γ) :=
  doubleEq (memberEq (widthEq h)) (actualEq h) (liftOEq (ctxEq h))

theorem readingEq (h : eval ρ x = state false k (.ex A) Γ)
    (a : eval ρ l = program (addr u (below false k A Γ)))
    (b : eval ρ r = program (addr v (indexF.neg :: openedCtx k A Γ))) :
    eval ρ (reading x l r) = program (addr (readTree k A Γ u v) Γ) :=
  exposeEq (memberEq (widthEq h)) (actualEq h) (ctxEq h)
    (markEq (exposedEq h)
      (requestEq (deniedEq h) (markedEq (exposedEq h)) (insideEq h) a) b)

end TimeTravelZF.Arithmetic.Certificate.BinderCode