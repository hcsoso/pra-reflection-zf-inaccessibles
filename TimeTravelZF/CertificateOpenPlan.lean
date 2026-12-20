import TimeTravelZF.CertificateOpenBack

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.OpenCode
open Program Stopping Coding PRLogic Scan
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Transfer
open Matrix (rows objects numbers)
open Rows (represents)
variable {n m k : Nat} {Γ : Ctx} {B : F}

open Pattern (eval consEval numeralEval)
open AddressCode (ctxCode quoted quotedValue label labelEq liftO liftOEq liftN liftNEq)
open TupleCode (loop call first rest firstEval restEval binaryEval params ctx stack
  runEval callEq packParams)
open TreeScan.Travel.Inputs
open Source.Quote (op addr)
variable {j s : Nat} {ρ : Fin n → Nat} {x y a b : Term n} {t : Tree} {p : Part}

open ArithTransfer Rows
open Matrix (bad payload)
open GroupCode (varEq)
open ObjectCode (widthEval)
open AddressCode (unpack unpackEq)
variable {A : Signed.Formula}

def base : Term 2 := .binary AuxCode.base (.var 0) (.var 1)
def rowsTerm : Term 2 := .binary AuxCode.body (.var 0) (.var 1)
def payloadTerm : Term 2 := .binary AuxCode.payload (.var 0) (.var 1)
def start : Term 2 := cons (.binary (AuxCode.wrap 11) (.var 0) base) .zero
def numbersCtx := ctx (Part.number.saved (.var 0) base start)
def objectsCtx := ctx (Part.object.saved Uniform.width rowsTerm numbersCtx)
def rowsCtx := ctx (Part.row.saved (.var 0) payloadTerm objectsCtx)
def outer (u : Term 2) :=
  Part.number.resume (.var 0) base start
    (Part.object.resume Uniform.width rowsTerm numbersCtx
      (Part.row.resume (.var 0) payloadTerm objectsCtx u))

theorem baseEq (k : Nat) (A : Signed.Formula) :
    eval (two k A.code) base = formulaCode (Specialize.base A k) :=
  (Layout.generic _ _ _).trans (AuxCode.baseEq k A)
theorem rowsEq (k : Nat) (A : Signed.Formula) :
    eval (two k A.code) rowsTerm = formulaCode (Specialize.body A k) :=
  (Layout.generic _ _ _).trans (AuxCode.bodyEq k A)
theorem payloadEq (k : Nat) (A : Signed.Formula) :
    eval (two k A.code) payloadTerm = formulaCode (payload A k) :=
  (Layout.generic _ _ _).trans (AuxCode.payloadEq k A)
theorem startEq (k : Nat) (A : Signed.Formula) :
    eval (two k A.code) start = ctxCode [bad A k] := by
  rw [start,consEval,binaryEval,varEq,baseEq,AuxCode.numbersEq,TupleCode.zeroEval]
  rfl
theorem numbersEq (k : Nat) (A : Signed.Formula) :
    eval (two k A.code) numbersCtx = ctxCode (levelN A k) :=
  Part.number.contextEval (varEq _ _) (baseEq k A) (startEq k A)
theorem objectsEq (k : Nat) (A : Signed.Formula) :
    eval (two k A.code) objectsCtx = ctxCode (levelO A k) :=
  Part.object.contextEval (widthEval _ _) (rowsEq k A) (numbersEq k A)
theorem rowsCtxEq (k : Nat) (A : Signed.Formula) :
    eval (two k A.code) rowsCtx = ctxCode (levelR A k) :=
  Part.row.contextEval (varEq _ _) (payloadEq k A) (objectsEq k A)

def least : Term 2 := .unary AuxCode.least (.var 0)
def obj : Term 2 := .binary AuxCode.matrix (.var 0) (.var 1)
def neg : Term 2 := cons (.numeral 8) (.binary AuxCode.signed (.var 1) .zero)
def rest : Term 2 := cons (.numeral 9) (.binary .pairCode obj neg)
def middle := cons least (cons rest rowsCtx)
def context := cons obj (cons neg middle)

theorem leastEq (k : Nat) (A : Signed.Formula) :
    eval (two k A.code) least = formulaCode (leastInductive k) := by
  rw [least,GroupCode.unaryEval,varEq,TupleCode.call,AuxCode.least,app₁,
    EmbeddedCode.leastEq,Source.eval_render,Rows.translateLeast]
theorem objEq (k : Nat) (A : Signed.Formula) :
    eval (two k A.code) obj = formulaCode (object k A) := by
  rw [obj,Layout.generic,AuxCode.matrix,app₁,ArithmeticTranslation.eval_bodyAt _ eval_valuePair,
    Source.eval_render]
  rfl
theorem negEq (k : Nat) (A : Signed.Formula) :
    eval (two k A.code) neg = formulaCode (numeric Signed.Term.var A).neg := by
  rw [neg,consEval,numeralEval,binaryEval,TupleCode.zeroEval,
    show eval (two k A.code) (.var 1) = A.code from rfl]
  exact congrArg (node 8) (AuxCode.signedEq A)
theorem restEq (k : Nat) (A : Signed.Formula) :
    eval (two k A.code) rest = formulaCode (part A k) := by
  rw [rest,consEval,numeralEval,binaryEval,eval_pairCode,objEq,negEq]; rfl
theorem middleEq (k : Nat) (A : Signed.Formula) :
    eval (two k A.code) middle = ctxCode (leastInductive k :: part A k :: levelR A k) :=
  AddressCode.extend (leastEq k A) (AddressCode.extend (restEq k A) (rowsCtxEq k A))
theorem contextEq (k : Nat) (A : Signed.Formula) :
    eval (two k A.code) context = ctxCode (level A k) :=
  AddressCode.extend (objEq k A) (AddressCode.extend (negEq k A) (middleEq k A))

def assemble (u : Term 2) := outer (unpack least rest rowsCtx (unpack obj neg middle u))

theorem assembleEq {u : Term 2} (h : eval (two k A.code) u = program (addr t (level A k))) :
    eval (two k A.code) (assemble u) = program (addr (cover A k t) [bad A k]) :=
  Part.number.resumeEval (varEq _ _) (baseEq k A) (startEq k A)
    (Part.object.resumeEval (widthEval _ _) (rowsEq k A) (numbersEq k A)
      (Part.row.resumeEval (varEq _ _) (payloadEq k A) (objectsEq k A)
        (unpackEq (leastEq k A) (restEq k A) (rowsCtxEq k A)
          (unpackEq (objEq k A) (negEq k A) (middleEq k A) h))))

def Reads (A : Signed.Formula) (ok : A.arity ≤ k) (u : Term 2) :=
  ∀ (data : Inputs (k+1) k k 0 Signed.Term.var (level A k))
    (hl : leastInductive k ∈ level A k) (ho : object k A ∈ level A k)
    (hn : (numeric Signed.Term.var A).neg ∈ level A k),
    eval (two k A.code) u = program (addr
      ((formulas A).read data ok (Nat.lt_succ_self _) hl ho hn).erase (level A k))

theorem addressEq {u : Term 2} (ok : A.arity ≤ k) (h : Reads A ok u) :
    eval (two k A.code) (assemble u) = program (BookCode.address A ok) := by
  obtain ⟨data,hl,ho,hn,e⟩ := erase A ok
  change _ = program (addr (Matrix.derive A ok).erase [bad A k])
  rw [e]
  exact assembleEq (h data hl ho hn)

def root (n : Nat) (u : Term 2) := ObjectCode.root n (assemble u)
theorem rootEq (n : Nat) {u : Term 2} (ok : A.arity ≤ k) (h : Reads A ok u) :
    eval (two k A.code) (root n u) = program (Specialize.rootProgram n A ok) :=
  ObjectCode.rootEval n A ok (addressEq ok h)

end TimeTravelZF.Arithmetic.Certificate.OpenCode