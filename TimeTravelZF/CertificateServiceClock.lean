import TimeTravelZF.CertificateServiceSegment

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

def retainForm (x y z : Term n) := Formula.imp (Internal.lower x (.unary .succ y))
  (.imp (Internal.lower y z) (Internal.lower x z))

def retainSchema : Formula 3 :=
  retainForm (.var 0) (.var 1) (.var 2)

def retainProof (x y z : Term n) : Proof [] (retainForm x y z) := by
  exact .impIntro (.impIntro (extendBound (withinPrev (.logical (.premise (.succ .zero))))
    (.logical (.premise .zero))))

def retain (lt : Slot.formulaPeak (retainSchema) < slot.arity)
    (x y z : Term n) : Procedure slot Δ (retainForm x y z) := by
  let σ : Fin 3 → Term n := (Fin.cases x (Fin.cases y (Fin.cases z Fin.elim0)))
  have h : Procedure slot Δ ((retainSchema).subst σ) :=
    .fixed σ (retainProof _ _ _) lt
  simp only [retainSchema,retainForm,Internal.lower,Formula.subst,Term.subst_unary,
    Term.subst_binary,Term.subst] at h
  exact h

theorem retainSmall : Slot.formulaPeak retainSchema < 4 := by decide

def reflexive (gt : 3 < slot.arity) (x : Term n) : Procedure slot Δ (Internal.lower x x) := by
  let A := Internal.lower (.var (n := 1) 0) (.var 0)
  let f : Fin 1 → Term n := Fin.cases x Fin.elim0
  have s : Slot.formulaPeak A < 4 := by decide
  have h : Procedure slot Δ (A.subst f) := .fixed f (withinSelf _) (Nat.lt_of_lt_of_le s gt)
  simp only [A,Internal.lower,Formula.subst,Term.subst_binary,Term.subst] at h
  exact h

def advanceTime (room : Space M k slot) (step : Step slot M k init rest fallback scanner cmd)
    (ih : Procedure slot Δ (Services.retained M cmd k init rest fallback scanner a table
      (loop M k cmd a t j) t))
    (yes : Procedure slot Δ (Frozen.serve M k (loop M k cmd a t j))) :
    Procedure slot Δ (Services.retained M cmd k init rest fallback scanner a table
      (loop M k cmd a t (.unary .succ j)) t) := by
  let x := loop M k cmd a t j
  let y := loop M k cmd a t (.unary .succ j)
  let gt := room.wide
  have h := (checkService gt M k j x (Travel.pair a t)).conjLeft.impElim yes
  have eq := (casesAt gt room.fields M k cmd a t j).conjLeft.impElim h
  have done := step ih.conjLeft yes
  have time := ih.conjRight
  have le := ((retain (Δ := Δ) (Nat.lt_of_lt_of_le retainSmall gt) (clock (.binary cmd a x)) (clock x) (clock t)).impElim
    done.conjLeft).impElim time
  have e : Procedure slot Δ (.eq (clock (.binary cmd a x)) (clock y)) :=
    .unary gt .leftCode (.unary gt .leftCode (.symm gt eq))
  exact join gt (move gt (.symm gt eq) done.conjRight)
    (.bound gt e (.small gt (.refl _)) le)

def holdTime (room : Space M k slot)
    (ih : Procedure slot Δ (Services.retained M cmd k init rest fallback scanner a table
      (loop M k cmd a t j) t))
    (no : Procedure slot Δ (Frozen.serve M k (loop M k cmd a t j)).neg) :
    Procedure slot Δ (Services.retained M cmd k init rest fallback scanner a table
      (loop M k cmd a t (.unary .succ j)) t) := by
  let x := loop M k cmd a t j
  let gt := room.wide
  have h := deny gt (checkService gt M k j x (Travel.pair a t)).conjRight no
  have eq := (casesAt gt room.fields M k cmd a t j).conjRight.impElim h
  have e := Procedure.symm gt eq
  exact join gt (move gt e ih.conjLeft)
    (.bound gt (.unary gt .leftCode (.unary gt .leftCode e)) (.small gt (.refl _)) ih.conjRight)

def keepTime (room : Space M k slot) (step : Step slot M k init rest fallback scanner cmd)
    (ih : Procedure slot Δ (Services.retained M cmd k init rest fallback scanner a table
      (loop M k cmd a t j) t)) :
    Procedure slot Δ (Services.retained M cmd k init rest fallback scanner a table
      (loop M k cmd a t (.unary .succ j)) t) := by
  refine .impElim (.impIntro (byCases (A := Frozen.serve M k (loop M k cmd a t j)) room.wide
    (.impIntro ?_) (.impIntro ?_))) ih
  · exact advanceTime room step (.logical (.premise (.succ .zero))) (.logical (.premise .zero))
  · exact holdTime room (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

def clockBound (room : Space M k slot) (step : Step slot M k init rest fallback scanner cmd)
    (a table t j₁ : Term n) :
    Procedure slot Δ (timing M cmd k init rest fallback scanner a table t j₁) := by
  let A := timing M cmd k init rest fallback scanner (rise a) (rise table) (rise t) (.var 0)
  have all : Procedure slot Δ (.all A) := by
    refine .induction A (Services.timeFree _ _ _ _ _ _ _ _ _ _ _) ?_ ?_
    · simp only [A,Formula.instantiate,timingSubst,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (join room.wide (move room.wide (.symm room.wide (replay room.wide room.fields M k cmd a t))
        (.logical (.premise .zero))) (.bound room.wide
          (.unary room.wide .leftCode (.unary room.wide .leftCode
            (.symm room.wide (replay room.wide room.fields M k cmd a t))))
          (.small room.wide (.refl _)) (reflexive room.wide (clock t))))
    · simp only [A,atSuccessor,timingSubst,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (keepTime room step (.impElim (.logical (.premise (.succ .zero)))
        (.logical (.premise .zero)))))
  simpa only [A,Formula.instantiate,timingSubst,dropRise,Term.subst,Fin.cases_zero] using
    Procedure.allElim j₁ all

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Service
