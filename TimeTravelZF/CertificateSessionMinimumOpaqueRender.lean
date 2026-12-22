import TimeTravelZF.CertificateSessionMinimumOpaqueCodes

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
open Service (dispatch test symbolicGate byCases constant deny retain retainSmall reflexive stopLaw)
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 4000000

namespace Session
variable {D : Session}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (modeAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared (skipped)
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate
open Mode.Screen
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Routing (emitSelected updateSelected)
namespace MinimumBody
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection

open CommandProof (advances)
open Arithmetic.Certificate
open History.Generate (triple)


namespace Opaque

set_option maxRecDepth 9000
open MinimumFold
open Slot (compiled)
open Scan (cons)
open ScannerCode (fixedP)


open Assembly Scan
open Pattern (Slots)
open History.Generate.Command

namespace Render
variable {m j : Nat} {S : Slot 2} {Ξ : List (Formula 2)} {σ : Slots 2 m}

def sameExpr (S : Slot 2) (σ τ : Fin m → Term 2)
    (eq : ∀ i, Proof Ξ (.eq (σ i) (τ i))) (t : Term m) :
    Proof Ξ (.eq (S.expr σ t) (S.expr τ t)) := by
  match t with
  | .var i => exact eq i
  | .app f xs =>
    exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
      (Slot.argsEq (xs := fun i => S.expr σ (xs i)) (ys := fun i => S.expr τ (xs i))
        (fun i => sameExpr S σ τ eq (xs i)))))

def pushEq {σ τ : Slots 2 m}
    (eq : ∀ d i, Proof Ξ (.eq (σ d i) (τ d i))) (d : Nat) (i : Fin (m+1)) :
    Proof Ξ (.eq (Pattern.extend σ d i) (Pattern.extend τ d i)) := by
  cases i using Fin.cases with
  | zero => exact .refl _
  | succ i => exact eq (d+1) i

def sameForm (S : Slot 2) {m : Nat} (σ τ : Slots 2 m)
    (eq : ∀ d i, Proof Ξ (.eq (σ d i) (τ d i))) (A : Formula m) :
    Proof Ξ (.eq (S.form σ A) (S.form τ A)) := by
  match A with
  | .falsum => exact .refl _
  | .eq x y => exact Template.pairMove 1 (sameExpr S _ _ (eq 0) x) (sameExpr S _ _ (eq 0) y)
  | .imp a b => exact Template.pairMove 3 (sameForm S σ τ eq a) (sameForm S σ τ eq b)
  | .conj a b => exact Template.pairMove 2 (sameForm S σ τ eq a) (sameForm S σ τ eq b)
  | .all a => exact mapTwo .nodeCode (.refl _) (sameForm S _ _ (pushEq eq) a)
  | .ex a => exact mapTwo .nodeCode (.refl _) (sameForm S _ _ (pushEq eq) a)

def app (S : Slot 2) (σ : Slots 2 m) (code : Term 2) (xs : Fin j → Term m) (d : Nat) :=
  appCode (.numeral j) code (S.tuple (σ d) xs)

def applyEq {code : Term 2} {f : Program j} (h : compiled S Ξ code f)
    (σ : Slots 2 m) (xs : Fin j → Term m) (d : Nat) :
    Proof Ξ (.eq (S.expr (σ d) (.app f xs)) (app S σ code xs d)) :=
  mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode h.symmEq (.refl _)))

def plug (σ : Slots 2 m) (u : Nat → Term 2) : Slots 2 (m+1) :=
  fun d => Fin.cases (u d) (σ d)

def plugEq (A : Formula (m+1)) {t : Term m} {u : Nat → Term 2}
    (h : ∀ d, Proof Ξ (.eq (S.expr (σ d) t) (u d))) :
    Proof Ξ (.eq (S.form σ (A.instantiate t)) (S.form (plug σ u) A)) := by
  unfold Formula.instantiate
  rw [← S.plugForm]
  refine sameForm S _ _ ?_ A
  intro d i
  cases i using Fin.cases with
  | zero => exact h d
  | succ i => exact .refl _

structure Context (m : Nat) where
  S : Slot 2
  σ : Slots 2 m
  D : Session
  a : Term m
  table : Term m
  t : Term m

namespace Context
variable (r : Context m)

def nextBody := advances r.D (rise r.a) (rise r.table) (rise r.t) (.var 0)
def wordBody :=
  let g := packed r.D.fuel r.D.k r.a
  let i := Term.unary .succ (clock r.t)
  let v := reg r.D.k r.D.policy g
  Formula.conj (.eq (rise (instruction r.D.k r.D.policy g i))
    (.ternary (Redirect.tickets r.D.k) (rise i) (Travel.pair (rise (v i)) (.var 0)) (rise g)))
    (.eq (rise (r.D.qAt r.a (.unary .succ i)))
      (.ternary (Redirect.updates r.D.k) (rise (Travel.pair i (v i)))
        (Travel.pair (rise (v (.unary .succ i))) (.var 0)) (rise g)))

theorem nextInst (t : Term m) :
    r.nextBody.instantiate t = advances r.D r.a r.table r.t t := by
  simp only [nextBody,advances,Formula.instantiate,Formula.subst,Internal.lower,activeSub,
    clock,fst,Term.subst_unary,Term.subst_binary,dropRise,Term.subst,Fin.cases_zero]

theorem wordInst (t : Term m) :
    r.wordBody.instantiate t = r.D.minimumObserved r.a (.unary .succ (clock r.t)) t := by
  simp only [wordBody,minimumObserved,Formula.instantiate,Formula.subst,Term.subst_ternary,
    Travel.pair,Term.subst_binary,dropRise,Term.subst,Fin.cases_zero]

def wordArgs :=
  let g := packed r.D.fuel r.D.k r.a
  let j := Term.unary .succ (clock r.t)
  let v := reg r.D.k r.D.policy g j
  triple j (Travel.pair v (offer v r.t)) g

def word (f : Term 2) := app r.S r.σ f r.wordArgs
def call (u : Term 2) := app r.S r.σ u (Fin.cases (Frozen.callAddress r.t) Fin.elim0 : Fin 1 → Term m) 0
def observed (f : Term 2) := r.S.form (plug r.σ (r.word f)) r.wordBody
def advanced (f : Term 2) :=
  r.S.form (plug r.σ (app r.S r.σ (Codes.packedCode f)
    (Fin.cases r.a (Fin.cases r.t Fin.elim0)))) r.nextBody

def observedEq {f : Term 2} {q : Program 3} (h : compiled r.S Ξ f q) :
    Proof Ξ (.eq (r.S.form r.σ (evidence r.D r.a r.t q)) (r.observed f)) := by
  unfold evidence
  rw [← r.wordInst]
  exact plugEq _ (applyEq h r.σ r.wordArgs)

def advancedEq (gt : 3 < r.S.arity) {f : Term 2} {q : Program 3} (h : compiled r.S Ξ f q) :
    Proof Ξ (.eq (r.S.form r.σ (advance r.D r.a r.table r.t (Legacy.binary q))) (r.advanced f)) := by
  unfold advance
  rw [← r.nextInst]
  let xs : Fin 2 → Term m := Fin.cases r.a (Fin.cases r.t Fin.elim0)
  exact plugEq _ (applyEq (Codes.packedAgreement gt h) r.σ xs)


variable (C : Codes)

def claimCode (xs p : Term 2) :=
  let fallback := r.S.expr (r.σ 0) (.unary GateCode.fallback (Frozen.callAddress r.t))
  arrow (r.S.form r.σ (r.D.waitingState r.a r.table r.t))
    (arrow (r.S.form r.σ (modeAt 2 r.t))
      (arrow (r.observed (C.resumeSearch.symbol xs p))
        (arrow (Assembly.neg (r.advanced (C.nextSearch.symbol xs p)))
          (equals (r.call (C.gateSearch.symbol xs p)) fallback))))

def witnessCode (x p : Term 2) :=
  let one := r.S.expr (r.σ 0) .one
  let v := app r.S r.σ (.binary C.nextSearch.test x p) (triple r.a r.t .zero) 0
  let ok := equals v one
  Assembly.conj (arrow (equals (r.call (.binary C.gateSearch.test x p)) one) ok)
    (Assembly.conj (equals (r.word (.binary C.resumeSearch.test x p) 0) v)
      (arrow (r.S.form r.σ (r.D.waitingState r.a r.table r.t))
        (arrow (r.S.form r.σ (modeAt 2 r.t))
          (arrow ok (arrow (r.observed (.binary C.resumeSearch.take x p))
            (r.advanced (.binary C.nextSearch.take x p)))))))

def arr {A B : Formula m} {x y : Term 2}
    (l : Proof Ξ (.eq (r.S.form r.σ A) x)) (q : Proof Ξ (.eq (r.S.form r.σ B) y)) :
    Proof Ξ (.eq (r.S.form r.σ (.imp A B)) (arrow x y)) := Template.pairMove 3 l q

def both {A B : Formula m} {x y : Term 2}
    (l : Proof Ξ (.eq (r.S.form r.σ A) x)) (q : Proof Ξ (.eq (r.S.form r.σ B) y)) :
    Proof Ξ (.eq (r.S.form r.σ (.conj A B)) (Assembly.conj x y)) := Template.pairMove 2 l q

def equal {a b : Term m} {x y : Term 2}
    (l : Proof Ξ (.eq (r.S.expr (r.σ 0) a) x)) (q : Proof Ξ (.eq (r.S.expr (r.σ 0) b) y)) :
    Proof Ξ (.eq (r.S.form r.σ (.eq a b)) (equals x y)) := Template.pairMove 1 l q

def gateApplied (σ : Slots 2 m) (z : Term m) {f : Term 2} {q : Program 1}
    (h : compiled S Ξ f q) :
    Proof Ξ (.eq (S.expr (σ 0) (.unary q z))
      (app S σ f (Fin.cases z Fin.elim0 : Fin 1 → Term m) 0)) := by
  let xs : Fin 1 → Term m := Fin.cases z Fin.elim0
  exact applyEq h σ xs 0

def calledEq {f : Term 2} {q : Program 1} (h : compiled r.S Ξ f q) :
    Proof Ξ (.eq (r.S.expr (r.σ 0) (.unary q (Frozen.callAddress r.t))) (r.call f)) :=
  gateApplied r.σ (Frozen.callAddress r.t) h

def claimEq (gt : 3 < r.S.arity) {xs p : Term 2} {s : Tail}
    (h : C.AtTail r.S Ξ xs p s) :
    Proof Ξ (.eq (r.S.form r.σ (claim r.D r.a r.table r.t s.view)) (r.claimCode C xs p)) :=
  r.arr (.refl (r.S.form r.σ (r.D.waitingState r.a r.table r.t)))
    (r.arr (.refl (r.S.form r.σ (modeAt 2 r.t))) (r.arr (r.observedEq h.resume)
    (r.arr (r.arr (r.advancedEq gt h.next) (.refl (r.S.form r.σ .falsum)))
      (r.equal (r.calledEq h.gate)
        (.refl (r.S.expr (r.σ 0) (.unary GateCode.fallback (Frozen.callAddress r.t))))))))

def witnessEq (gt : 3 < r.S.arity) {x p : Term 2} {e : Head}
    (h : C.AtHead r.S Ξ x p e) :
    Proof Ξ (.eq (r.S.form r.σ (witness r.D r.a r.table r.t e)) (r.witnessCode C x p)) := by
  have v := applyEq h.check r.σ (triple r.a r.t .zero) 0
  have hit := r.equal v (Proof.refl (Δ := Ξ) (r.S.expr (r.σ 0) .one))
  exact r.both (r.arr
    (r.equal (r.calledEq h.gate) (.refl (r.S.expr (r.σ 0) .one))) hit)
    (r.both (r.equal (applyEq h.physical r.σ r.wordArgs 0) v)
      (r.arr (.refl (r.S.form r.σ (r.D.waitingState r.a r.table r.t)))
        (r.arr (.refl (r.S.form r.σ (modeAt 2 r.t))) (r.arr hit
        (r.arr (r.observedEq h.resume) (r.advancedEq gt h.next))))))

end Context
end Render
end Opaque
end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
