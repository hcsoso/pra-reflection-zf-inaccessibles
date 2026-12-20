import TimeTravelZF.CertificatePolicyStart

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Arithmetic Arithmetic.Program PRLogic Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
variable {n m k : Nat} {Δ : List (Formula n)} {b g c a idx : Term n} {pol : Program 3}

open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve
open History History.Generate Launch.BankSeed.Numerals
open PRA PRA.Specialize TreeScan TreeScan.Travel.Grid Stopping
variable {s r z : Term n} {slot : Slot 2}
set_option maxHeartbeats 4000000

def crossing (k : Nat) (c a r z s : Term n) :=
  let g := Launch.root k c a
  let t := (Generate.decode r).tape
  let u := (Generate.decode s).tape
  Formula.imp (.eq s (.ternary (Batch.Mixed.machine k) (fst g) r z))
    (.imp (Batch.Mixed.guard k (fst g) r z)
      (.imp (secure k g r)
        (.conj (secure k g s)
          (.conj (.eq (.binary (game k).legal (.unary .succ (Launch.amount c)) t) .one)
            (.eq (.binary Inaccessible.proper t u) .one)))))

def crossingProof (k : Nat) (c a r z s : Term n) : Proof [] (crossing k c a r z s) := by
  let g := Launch.root k c a
  let Γ := [secure k g r, Batch.Mixed.guard k (fst g) r z,
    Formula.eq s (.ternary (Batch.Mixed.machine k) (fst g) r z)]
  have out : Proof Γ (.eq s (.ternary (Batch.Mixed.machine k) (fst g) r z)) :=
    .logical (.premise (.succ (.succ .zero)))
  have prev : Proof Γ (secure k g r) := .logical (.premise .zero)
  have next := Batch.Mixed.advanceWord (out.eqTrans (Batch.Mixed.machineEq _ _ _ _))
    (.logical (.premise (.succ .zero))) prev
  have eq := (Launch.readRoot (Δ := Γ) k c a).budget
  refine .impIntro (.impIntro (.impIntro (.conjIntro (.conjLeft next) ?_)))
  exact .conjIntro ((mapTwo (game k).legal eq.symmEq (.refl _)).eqTrans
    (Permanent.legal (.conjLeft (.conjLeft prev))))
    ((mapTwo Inaccessible.proper (.refl _) (Proof.conjRight next).symmEq).eqTrans (properSnoc _ _))

open Launch Launch.BankSeed Launch.BankSeed.Numerals.Batch
theorem guardSub (σ : Fin n → Term m) (k : Nat) (x r z : Term n) :
    (Batch.Mixed.guard k x r z).subst σ =
      Batch.Mixed.guard k (x.subst σ) (r.subst σ) (z.subst σ) := by
  simp only [Batch.Mixed.guard,Batch.guard,Insertion.allowed,level,debit,charge,pointer,parts,Batch.allowed,Frame.fuel,controls,Merge.inBoard,Permanent.width,config,
    commandGuard,drawOptions,numberSubst,drawGuard,resetGuard,travelGuard,Generate.opcode,grade,
    raw,Generate.decode,chargedBody,Target.body,Target.board,Target.pair,Permanent.tag,companions,
    mem,Return.ordinary,Return.tick,Return.history,Return.credit,Return.same,Travel.slot,
    Internal.lower,pair,fst,snd,Script.Scan.nonzeroTerm,Formula.neg,Formula.subst,Term.subst_binary,
    Term.subst_unary,Term.subst_ternary,Term.subst_zero,Term.subst_one]
  all_goals rfl

def advanceSchema (k : Nat) : Formula 5 :=
  crossing k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)

def advanceInstance (lt : Slot.formulaPeak (advanceSchema k) < slot.arity)
    (c a r z s : Term n) : Procedure slot Δ (crossing k c a r z s) := by
  let f : Fin 5 → Term n := Fin.cases c (Fin.cases a (triple r z s))
  have h : Procedure slot Δ ((advanceSchema k).subst f) :=
    .fixed f (crossingProof k _ _ _ _ _) lt
  simp only [advanceSchema,crossing,Formula.subst,guardSub,secureSub,Term.subst_ternary,
    Term.subst_binary,Term.subst_one,Launch.amount,Generate.decode,fst,snd,
    Term.subst_unary,rootSub,Term.subst] at h
  exact h

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
