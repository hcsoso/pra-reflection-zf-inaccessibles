import TimeTravelZF.CertificateReturnInputs

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Service
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open Transfer.Funded (Model)
open Frozen Frozen.Services
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
open TimeTravelZF.JournalEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared renaming state → sharedState, advanced → sharedAdvance, stateSubst → serviceSubst
variable {n k : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {M : Model} {init : Program 1} {rest fallback scanner : Program 3}
variable {a t u v j table : Term n} {cmd : Program 2}
set_option maxHeartbeats 4000000

def reflected (M : Model) (k : Nat) (j t b : Term n) :=
  let x := Term.ternary (serviceGate M k) j t b
  Formula.conj (.imp (Frozen.serve M k t) (.eq x .one)) (.imp (.eq x .one) (Frozen.serve M k t))

def gateLaw (M : Model) (k : Nat) : Formula 3 :=
  reflected M k (.var 0) (.var 1) (.var 2)

def gateProof (M : Model) (k : Nat) : Proof [] (gateLaw M k) :=
  .conjIntro (.impIntro ((reflects M k (.var 0) (.var 1) (.var 2)).give (.logical (.premise .zero))))
    (.impIntro ((reflects M k (.var 0) (.var 1) (.var 2)).take (.logical (.premise .zero))))

def guardAt (lt : Slot.formulaPeak (gateLaw M k) < slot.arity) (j t b : Term n) :
    Procedure slot Δ (reflected M k j t b) := by
  let σ := History.Generate.triple j t b
  have h : Procedure slot Δ ((gateLaw M k).subst σ) := .fixed σ (gateProof M k) lt
  simp only [gateLaw,reflected,Formula.subst,Frozen.serveSubst,Term.subst_one,Term.subst_ternary,Term.subst] at h
  exact h

def replay (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (M : Model) (k : Nat) (cmd : Program 2) (a t : Term n) :
    Procedure slot Δ (.eq (loop M k cmd a t .zero) t) := by
  have r : ArithmeticRow Δ (.eq (loop M k cmd a t .zero) (snd (Travel.pair a t))) :=
    ⟨recBase (Travel.pair a t) .rightCode (tick M k cmd),fun _ _ => trivial⟩
  exact .chainEq gt (.small gt r) (.second lt (.small gt (.refl _)))

def casesAt (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (M : Model) (k : Nat) (cmd : Program 2) (a t j : Term n) :
    let v := loop M k cmd a t j
    let u := loop M k cmd a t (.unary .succ j)
    let b := Travel.pair a t
    let x := Term.app (serviceGate M k) (History.Generate.triple j v b)
    Procedure slot Δ (.conj (.imp (.eq x .one) (.eq u (.binary cmd a v)))
      (.imp (Formula.eq x .one).neg (.eq u v))) := by
  let v := loop M k cmd a t j
  let u := loop M k cmd a t (.unary .succ j)
  let b := Travel.pair a t
  let σ := History.Generate.triple j v b
  let x := Term.app (serviceGate M k) σ
  have e : ArithmeticRow Δ (.eq u (.app (tick M k cmd) σ)) :=
    ⟨recStep j b .rightCode (tick M k cmd),fun _ _ => trivial⟩
  have r := Gates.selection (ArithmeticRow.refl (Δ := Δ) x)
    (.binaryApp cmd (.unaryApp .leftCode (.project σ 2)) (.project σ 1)) (.project σ 1)
  have d := Gates.choose gt (e.eqTrans r)
  have p : Procedure slot Δ (.eq (.binary cmd (fst b) v) (.binary cmd a v)) :=
    .binary gt cmd (.first lt (.small gt (.refl b))) (.small gt (.refl v))
  have rule : ArithmeticRow Δ (.imp (.eq (.binary cmd (fst b) v) (.binary cmd a v))
      (.imp (.imp (.eq x .one) (.eq u (.binary cmd (fst b) v)))
        (.imp (.eq x .one) (.eq u (.binary cmd a v))))) :=
    .impIntro (.impIntro (.impIntro (.eqTrans
      (.impElim (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))
      (.logical (.premise (.succ (.succ .zero)))))))
  exact join gt (((Procedure.small gt rule).impElim p).impElim d.conjLeft) d.conjRight

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Service
