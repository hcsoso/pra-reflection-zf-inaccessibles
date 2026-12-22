import TimeTravelZF.CertificateSessionMinimumPackTemplate
import TimeTravelZF.CertificatePackedRename
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.MinimumBody.Opaque (Codes)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open PathFold.Packed.Vector (pack programFor)
open Uniform.Fields (ordinaryCode)
open Uniform.Fields.Searches (Installed data)
open ScannerCode (fixedP)
open Pattern (Slots)
variable {m n : Nat} {Δ : List (Formula 2)} {xs : Term 2}
set_option maxHeartbeats 350000
set_option maxRecDepth 5000



open AmbientData.FramePack (inputs)


open PathFold.Packed

def Expressible (f : Term 2 → Term 2) : Prop :=
  ∃ u : Term 3, ∀ xs, u.subst (bind xs) = f xs

def Frame (S : Term 2 → Slot 2) : Prop :=
  ∃ t : Slot 3, ∀ xs, Rename.slot (bind xs) t = S xs

namespace Expressible
variable {f g h : Term 2 → Term 2}

theorem const (t : Term 2) : Expressible (fun _ => t) := ⟨lift t,liftEq t⟩
theorem variableArg : Expressible id := ⟨.var 2,fun _ => rfl⟩

theorem unary (u : Program 1) (a : Expressible f) :
    Expressible (fun x => .unary u (f x)) := by
  obtain ⟨t,e⟩ := a
  exact ⟨.unary u t,fun x => by rw [Term.subst_unary,e]⟩

theorem binary (u : Program 2) (a : Expressible f) (b : Expressible g) :
    Expressible (fun x => .binary u (f x) (g x)) := by
  obtain ⟨s,e⟩ := a
  obtain ⟨t,j⟩ := b
  exact ⟨.binary u s t,fun x => by rw [Term.subst_binary,e,j]⟩

theorem ternary (u : Program 3) (a : Expressible f) (b : Expressible g) (c : Expressible h) :
    Expressible (fun x => .ternary u (f x) (g x) (h x)) := by
  obtain ⟨r,d⟩ := a
  obtain ⟨s,e⟩ := b
  obtain ⟨t,j⟩ := c
  exact ⟨.ternary u r s t,fun x => by rw [Term.subst_ternary,d,e,j]⟩

theorem cons (a : Expressible f) (b : Expressible g) :
    Expressible (fun x => Scan.cons (f x) (g x)) := binary _ a b

theorem guard (a : Expressible f) (b : Expressible g) (c : Expressible h) :
    Expressible (fun x => RootCode.guardTerm (f x) (g x) (h x)) := ternary _ a b c

theorem gate (a : Expressible f) : Expressible (fun x => RootCode.gate (f x)) :=
  guard (binary _ a (const _)) a (const _)

theorem three (a : Expressible f) : Expressible (fun x => RootCode.guardThree (f x)) :=
  guard (binary _ a (const _)) a (const _)

theorem select (n : Nat) (a : Expressible f) (b : Expressible g) (c : Expressible h) :
    Expressible (fun x => GateCode.select n (f x) (g x) (h x)) := by
  obtain ⟨r,d⟩ := a
  obtain ⟨s,e⟩ := b
  obtain ⟨t,j⟩ := c
  refine ⟨GateCode.select n r s t,fun x => ?_⟩
  simp only [GateCode.select,GateCode.less,GateCode.threeArgs,GateCode.app,
    Pattern.substCons,numberSubst,d,e,j]

theorem wrap (k : Nat) (a : Expressible f) :
    Expressible (fun x => GateCode.wrap k (f x)) := by
  obtain ⟨t,e⟩ := a
  refine ⟨GateCode.wrap k t,fun x => ?_⟩
  simp only [GateCode.wrap,GateCode.insert,GateCode.checked,GateCode.select,
    GateCode.less,GateCode.threeArgs,GateCode.app,Pattern.substCons,numberSubst,e]

end Expressible

namespace Frame
variable {S : Term 2 → Slot 2}

theorem form (h : Frame S) (σ : Slots 2 m) (A : Formula m) :
    Expressible (fun x => (S x).form σ A) := by
  obtain ⟨s,e⟩ := h
  let τ : Slots 3 m := fun d i => lift (σ d i)
  refine ⟨s.form τ A,fun x => ?_⟩
  have q : Pattern.replace (bind x) τ = σ := funext fun d => funext fun i => liftEq _ _
  rw [Rename.subForm,e,q]

theorem code (h : Frame S) (f : Program m) :
    Expressible (fun x => (S x).code f) := by
  obtain ⟨s,e⟩ := h
  exact ⟨s.code f,fun x => by rw [Rename.subCode,e]⟩

end Frame
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack
