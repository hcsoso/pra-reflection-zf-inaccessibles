import TimeTravelZF.CertificateSessionRegularResetBase

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.IndexedReset
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel
open Inaccessible.Deduction.Permanent Inaccessible.Deduction.Permanent.Merge.Reserve
open History History.Generate.Command Launch.BankSeed.Numerals
open Arithmetic.Certificate.Parameter
variable {n k : Nat} {Δ : List (Formula n)} {g v s x : Term n}
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option pp.maxSteps 240

open History.Generate Batch Batch.Mixed

def accepted (allow : Proof Δ (Frame.mayPin k (Generate.decode v).board x)) :
    Proof Δ (Batch.Mixed.guard k (fst g) v (order v x)) := by
  let src := Generate.decode v
  have out := resetEq (Δ := Δ) x (Frame.unpack src.board)
  have down := Frame.descend (header g).budget src.log allow
  exact originalOK (.refl v) (.refl _) (resetOK (src := src)
    (cfg := header g) out (Frame.unpack src.board) down)

def written (e : Proof Δ (.eq s (.ternary (Batch.Mixed.machine k) (fst g) v (order v x)))) :
    Proof Δ (result k g v s x) := by
  let src := Generate.decode v
  let b := src.board
  have out := resetEq (Δ := Δ) x (Frame.unpack b)
  have eq := (e.eqTrans (Batch.Mixed.machineEq _ _ _ _)).eqTrans
    ((originalEq (.refl v) (.refl (order v x)) k (fst g)).eqTrans (updateEq _ _ _ _))
  have data := rightField (rightField out)
  have written := Generate.second eq (leftField out)
  have arg := rightField (rightField (rightField data))
  have ds := leftField (leftField data)
  have gr := rightField (leftField data)
  have ms := leftField (rightField data)
  have body := mapTwo .pairCode ds (mapTwo .pairCode gr (mapTwo .pairCode ms
    (mapTwo .pairCode (.refl (header g).budget) (mapOne .succ arg))))
  have encoded : Proof Δ (.eq s (Generate.encode (resetRow k (header g) src (fst b) (parts b) (companions b) x))) :=
    written.eqTrans (mapTwo .pairCode
      (mapTwo .pairCode (mapTwo .pairCode (.refl _) body) (.refl _))
      (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _)
        (mapTwo (game k).snoc (.refl _) (mapTwo .nodeCode (.refl _) arg))))))
  have top := leftField (leftField encoded)
  have tail := rightField (rightField (rightField encoded))
  exact .conjIntro (leftField top) (.conjIntro (rightField top)
    (.conjIntro (leftField tail) (rightField tail)))

def law (k : Nat) (σ : Fin 4 → Term n) :=
  let g := σ 0
  let v := σ 1
  let s := σ 2
  let x := σ 3
  Formula.imp (Frame.mayPin k (Generate.decode v).board x)
    (.conj (Batch.Mixed.guard k (fst g) v (order v x))
      (.imp (secure k g v) (.imp (secure k g s)
        (.imp (.eq s (.ternary (Batch.Mixed.machine k) (fst g) v (order v x)))
          (result k g v s x)))))

def proof (k : Nat) : Proof [] (law k Term.var) :=
  .impIntro (.conjIntro (accepted (x := .var 3) (.logical (.premise .zero)))
    (.impIntro (.impIntro (.impIntro (written (.logical (.premise .zero)))))))

theorem resultSub {m : Nat} (σ : Fin n → Term m) (k : Nat) (g v s x : Term n) :
    (result k g v s x).subst σ = result k (g.subst σ) (v.subst σ) (s.subst σ) (x.subst σ) := by
  (subst_formulas result)
  all_goals simp only [Generate.decode,History.header,fst,snd,Term.subst_unary]
  all_goals rfl

theorem lawSub (k : Nat) (σ : Fin 4 → Term n) :
    (law k Term.var).subst σ = law k σ := by
  simp only [law,Formula.subst,guardSub,secureSub,resultSub,Term.subst]
  (subst_formulas Frame.mayPin order)
  all_goals simp only [Generate.decode,fst,snd,Term.subst_unary,Term.subst]
  all_goals rfl

def applyAt {S : Arithmetic.Certificate.Parameter.Slot 2}
    (bound : Slot.formulaPeak (law k Term.var) < S.arity)
    (σ : Fin 4 → Term n) : Procedure S Δ (law k σ) := by
  rw [← lawSub]
  exact .fixed σ (proof k) bound

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.IndexedReset
