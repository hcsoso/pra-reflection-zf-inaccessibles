import TimeTravelZF.CertificateOpenDown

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

open Scan.MP (fstNode sndNode)
namespace Part

def ascend (x : Term n) :=
  let page := first (rest x)
  cons (AddressCode.cell 1 (first page) (rest page) (first x) AddressCode.nil) (rest (rest x))
def back := Test.term (ascend (.var (n := 1) 0))
theorem closeEq (p : Part) (ha : eval ρ a = p.code j B)
    (hg : eval ρ b = ctxCode Γ) (ht : eval ρ y = program (addr t (p.extend j B Γ))) :
    eval ρ (AddressCode.cell 1 a b y AddressCode.nil) = program (addr (p.step j B t) Γ) := by
  have e := AddressCode.cellEq 1 (p := op (p.step j B (.clash B))) ha hg ht
    (r := Source.Quote.lit 0) (numeralEval ρ _)
  cases p <;> exact e

theorem ascendEq (p : Part) (B : F) (j : Nat) (Γ : Ctx) (t : Tree) (s : Nat)
    (h : eval ρ x = node (program (addr t (p.extend j B Γ))) (p.save j B Γ s)) :
    eval ρ (ascend x) = node (program (addr (p.step j B t) Γ)) s := by
  let page := first (rest x)
  have a : eval ρ (first page) = p.code j B := by
    simp only [page,firstEval,restEval,h,save,sndNode,fstNode]
  have g : eval ρ (rest page) = ctxCode Γ := by
    simp only [page,firstEval,restEval,h,save,sndNode,fstNode]
  have u : eval ρ (first x) = program (addr t (p.extend j B Γ)) := by rw [firstEval,h,fstNode]
  unfold ascend
  dsimp only
  rw [consEval,closeEq p a g u,restEval,restEval,h,save,sndNode,sndNode]

theorem backEq (p : Part) (B : F) (j : Nat) (Γ : Ctx) (t : Tree) (s : Nat) :
    loop back j (node (program (addr t (p.finish B j Γ))) (p.history B j Γ s)) =
      node (program (addr (p.build B j t) Γ)) s := by
  induction j generalizing Γ s with
  | zero => rfl
  | succ j ih =>
    rw [TupleCode.advance,finish,history,ih,build,back,callEq]
    exact ascendEq p B j Γ (p.build B j t) s rfl

def saved (p : Part) (i u g : Term 2) :=
  Term.binary (TupleCode.run p.down) i (cons i (cons u (cons g .zero)))
def resume (p : Part) (i u g l : Term 2) :=
  first (.binary (TupleCode.run back) i (cons l (stack (p.saved i u g))))

variable {σ : Fin 2 → Nat} {i u g l : Term 2}
theorem savedEval (p : Part) (hi : eval σ i = j) (hu : eval σ u = formulaCode B)
    (hg : eval σ g = ctxCode Γ) :
    eval σ (p.saved i u g) = init 0 B (p.finish B j Γ) (p.history B j Γ 0) := by
  simp only [saved,runEval,consEval,hi,hu,hg,TupleCode.zeroEval,packParams]
  exact downEq _ _ _ _ _

theorem contextEval (p : Part) (hi : eval σ i = j) (hu : eval σ u = formulaCode B)
    (hg : eval σ g = ctxCode Γ) :
    eval σ (ctx (p.saved i u g)) = ctxCode (p.finish B j Γ) := by
  simp only [ctx,firstEval,restEval,savedEval p hi hu hg,init,params,sndNode,fstNode]

theorem resumeEval (p : Part) (hi : eval σ i = j) (hu : eval σ u = formulaCode B)
    (hg : eval σ g = ctxCode Γ)
    (hl : eval σ l = program (addr t (p.finish B j Γ))) :
    eval σ (p.resume i u g l) = program (addr (p.build B j t) Γ) := by
  simp only [resume,firstEval,runEval,consEval,hi,hl,stack,restEval,savedEval p hi hu hg,init,params,sndNode]
  exact (congrArg Scan.MP.fstN (backEq p B j Γ t 0)).trans (fstNode _ _)

end Part
end TimeTravelZF.Arithmetic.Certificate.OpenCode