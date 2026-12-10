import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup

/-!
# SOP graph of the H-CZ-T-H construction


This file formalises the combinatorial part of Lemma 7 of
arXiv:2605.29944 for the `D_{m,g}` family: a gate sequence
`H^n ; CZ^E ; T^T ; H^n` has SOP variable graph exactly `E`, gate count
`2 |V| + |E| + |T|`, and T-count `|T|`.

The reconstruction state tracks the currently free wire segment of each
qubit. A Hadamard toggles the free/pinned status; a CZ records an oriented
edge only when both endpoints are free; a T gate is unary and records no
edge. This is the one-free-segment-per-qubit abstraction used by the
`D_{m,g}` construction, which has exactly two Hadamard layers.
-/

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

namespace CircuitSimulationCostFrontier

/-- Syntax of the H-CZ-T gate list. `CZ` stores an oriented pair; the
underlying graph is its symmetric closure. -/
inductive Gate (V : Type*) where
  | H : V → Gate V
  | CZ : V → V → Gate V
  | T : V → Gate V
deriving DecidableEq

/-- SOP reconstruction state. `free` lists the qubits whose current wire
segment is free (not pinned by the first or last Hadamard layer); `edges`
accumulates oriented SOP edges. -/
structure SOPState (V : Type*) where
  free : List V
  edges : List (V × V)

variable {V : Type*} [DecidableEq V]

/-- Initial state: every wire is pinned and no SOP edge has been recorded. -/
def initialState : SOPState V := { free := [], edges := [] }

/-- One gate step. `H` toggles the free status of its qubit; `CZ` records the
edge only if both endpoints are free; `T` changes neither. -/
def step (s : SOPState V) : Gate V → SOPState V
  | Gate.H q =>
      { s with free := if q ∈ s.free then s.free.erase q else q :: s.free }
  | Gate.CZ u v =>
      if u ∈ s.free ∧ v ∈ s.free then
        { s with edges := s.edges ++ [(u, v)] }
      else s
  | Gate.T _ => s

/-- Execute a gate list from a state. -/
def run (gates : List (Gate V)) (s : SOPState V) : SOPState V :=
  gates.foldl step s

/-- Hadamard layer on a vertex list. -/
def hadamardLayer (verts : List V) : List (Gate V) := verts.map Gate.H

/-- CZ layer on an oriented edge list. -/
def czLayer (E : List (V × V)) : List (Gate V) :=
  E.map (fun p => Gate.CZ p.1 p.2)

/-- T layer on a vertex list. -/
def tLayer (T : List V) : List (Gate V) := T.map Gate.T

/-- The H-CZ-T-H gate sequence attached to `(verts, E, T)`. -/
def circuit (verts : List V) (E : List (V × V)) (T : List V) : List (Gate V) :=
  hadamardLayer verts ++ czLayer E ++ tLayer T ++ hadamardLayer verts

@[simp] theorem run_nil (s : SOPState V) : run [] s = s := rfl

@[simp] theorem run_cons (g : Gate V) (gs : List (Gate V)) (s : SOPState V) :
    run (g :: gs) s = run gs (step s g) := rfl

theorem run_append (gs hs : List (Gate V)) (s : SOPState V) :
    run (gs ++ hs) s = run hs (run gs s) := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih => simp [run_cons, ih]

@[simp] theorem step_H_free (s : SOPState V) (q : V) :
    (step s (Gate.H q)).free =
      if q ∈ s.free then s.free.erase q else q :: s.free := by
  simp only [step]

@[simp] theorem step_H_edges (s : SOPState V) (q : V) :
    (step s (Gate.H q)).edges = s.edges := by
  simp only [step]

@[simp] theorem step_T (s : SOPState V) (q : V) : step s (Gate.T q) = s := rfl

@[simp] theorem step_CZ_free (s : SOPState V) (u v : V) :
    (step s (Gate.CZ u v)).free = s.free := by
  simp only [step]
  split <;> rfl

@[simp] theorem step_CZ_edges (s : SOPState V) (u v : V) :
    (step s (Gate.CZ u v)).edges =
      if u ∈ s.free ∧ v ∈ s.free then s.edges ++ [(u, v)] else s.edges := by
  simp only [step]
  split <;> rfl

theorem run_map_T (T : List V) (s : SOPState V) : run (T.map Gate.T) s = s := by
  induction T generalizing s with
  | nil => rfl
  | cons q T ih => simp [run_cons, ih]

theorem run_tLayer (T : List V) (s : SOPState V) : run (tLayer T) s = s := by
  simpa [tLayer] using run_map_T T s

theorem run_map_H_edges (verts : List V) (s : SOPState V) :
    (run (verts.map Gate.H) s).edges = s.edges := by
  induction verts generalizing s with
  | nil => rfl
  | cons q verts ih => simp [run_cons, ih]

theorem run_hadamardLayer_edges (verts : List V) (s : SOPState V) :
    (run (hadamardLayer verts) s).edges = s.edges := by
  simpa [hadamardLayer] using run_map_H_edges verts s

/-- `FreeOn s L` says that the free qubits of `s` are exactly those in `L`. -/
def FreeOn (s : SOPState V) (L : List V) : Prop :=
  ∀ v, v ∈ s.free ↔ v ∈ L

theorem freeOn_H (s : SOPState V) (L : List V) (h : FreeOn s L) (q : V)
    (hq : q ∉ L) : FreeOn (step s (Gate.H q)) (q :: L) := by
  intro v
  have hqfree : q ∉ s.free := fun hq' => hq ((h q).mp hq')
  by_cases hvq : v = q
  · subst hvq
    simp [step_H_free, hqfree]
  · have hmem : v ∈ s.free.erase q ↔ v ∈ s.free := List.mem_erase_of_ne hvq
    simp [step_H_free, hqfree, h v, hvq]

theorem freeOn_run_H_from (verts : List V) (s : SOPState V) (L : List V)
    (h : FreeOn s L) (hnd : verts.Nodup)
    (hdisj : ∀ v, v ∈ L → v ∉ verts) :
    FreeOn (run (verts.map Gate.H) s) (verts ++ L) := by
  induction verts generalizing s L with
  | nil => simpa using h
  | cons q verts ih =>
      obtain ⟨hq, hnd'⟩ := List.nodup_cons.mp hnd
      have hqL : q ∉ L := fun hqL => hdisj q hqL (by simp)
      have hstep : FreeOn (step s (Gate.H q)) (q :: L) := freeOn_H s L h q hqL
      have hdisj' : ∀ v, v ∈ (q :: L) → v ∉ verts := by
        intro v hv hvqs
        rcases List.mem_cons.mp hv with rfl | hvL
        · exact hq hvqs
        · exact hdisj v hvL (List.mem_cons_of_mem q hvqs)
      have hres := ih (step s (Gate.H q)) (q :: L) hstep hnd' hdisj'
      simp only [List.map_cons, run_cons]
      have hperm : ∀ v, v ∈ verts ++ (q :: L) ↔ v ∈ (q :: verts) ++ L := by
        intro v
        simp only [List.mem_append, List.mem_cons]
        tauto
      intro v
      rw [hres v, hperm v]

/-- After the first Hadamard layer on a complete `Nodup` vertex list, every
listed qubit is free. -/
theorem freeOn_run_H (verts : List V) (hnd : verts.Nodup) :
    FreeOn (run (hadamardLayer verts) initialState) verts := by
  simpa [hadamardLayer] using
    freeOn_run_H_from verts initialState [] (by intro v; simp [initialState]) hnd (by simp)

theorem run_map_CZ_edges_of_freeOn (E : List (V × V)) (s : SOPState V)
    (verts : List V) (h : FreeOn s verts)
    (hE : ∀ u v, (u, v) ∈ E → u ∈ verts ∧ v ∈ verts) :
    (run (E.map (fun p => Gate.CZ p.1 p.2)) s).edges = s.edges ++ E := by
  induction E generalizing s with
  | nil => simp
  | cons p E ih =>
      obtain ⟨u, v⟩ := p
      have hp : u ∈ s.free ∧ v ∈ s.free :=
        ⟨(h u).mpr (hE u v (by simp)).1, (h v).mpr (hE u v (by simp)).2⟩
      have h' : FreeOn (step s (Gate.CZ u v)) verts := by
        intro w
        simpa [step_CZ_free] using h w
      have htail : ∀ a b, (a, b) ∈ E → a ∈ verts ∧ b ∈ verts := by
        intro a b hab
        exact hE a b (by simp [hab])
      have hres := ih (step s (Gate.CZ u v)) h' htail
      simp [run_cons, step_CZ_edges, hp, hres]

theorem run_czLayer_edges_of_freeOn (E : List (V × V)) (s : SOPState V)
    (verts : List V) (h : FreeOn s verts)
    (hE : ∀ u v, (u, v) ∈ E → u ∈ verts ∧ v ∈ verts) :
    (run (czLayer E) s).edges = s.edges ++ E := by
  simpa [czLayer] using run_map_CZ_edges_of_freeOn E s verts h hE

/-- **SOP graph of the H-CZ-T-H construction.** If `verts` is a `Nodup` list
and every edge of `E` has both endpoints in `verts`, then the SOP edge list
of `H ; CZ^E ; T^T ; H` is exactly `E`. -/
theorem sopEdges_circuit (verts : List V) (E : List (V × V)) (T : List V)
    (hnd : verts.Nodup)
    (hE : ∀ u v, (u, v) ∈ E → u ∈ verts ∧ v ∈ verts) :
    (run (circuit verts E T) initialState).edges = E := by
  unfold circuit
  rw [run_append, run_append, run_append]
  have hmid := run_czLayer_edges_of_freeOn E
    (run (hadamardLayer verts) initialState) verts
    (freeOn_run_H verts hnd) hE
  rw [run_tLayer, run_hadamardLayer_edges, hmid, run_hadamardLayer_edges]
  simp [initialState]

/-- Number of T gates in a gate list. -/
def tCount : List (Gate V) → ℕ
  | [] => 0
  | Gate.T _ :: gs => tCount gs + 1
  | _ :: gs => tCount gs

theorem tCount_append (gs hs : List (Gate V)) :
    tCount (gs ++ hs) = tCount gs + tCount hs := by
  induction gs with
  | nil => simp [tCount]
  | cons g gs ih =>
      cases g with
      | H q => simp [tCount, ih]
      | CZ u v => simp [tCount, ih]
      | T q =>
          change tCount (gs ++ hs) + 1 = tCount gs + 1 + tCount hs
          rw [ih]
          omega

theorem tCount_map_H (verts : List V) : tCount (verts.map Gate.H) = 0 := by
  induction verts with
  | nil => rfl
  | cons q verts ih => simp [tCount, ih]

@[simp] theorem tCount_hadamardLayer (verts : List V) :
    tCount (hadamardLayer verts) = 0 := by
  simpa [hadamardLayer] using tCount_map_H verts

theorem tCount_map_CZ (E : List (V × V)) :
    tCount (E.map (fun p => Gate.CZ p.1 p.2)) = 0 := by
  induction E with
  | nil => rfl
  | cons p E ih => obtain ⟨u, v⟩ := p; simp [tCount, ih]

@[simp] theorem tCount_czLayer (E : List (V × V)) : tCount (czLayer E) = 0 := by
  simpa [czLayer] using tCount_map_CZ E

theorem tCount_map_T (T : List V) : tCount (T.map Gate.T) = T.length := by
  induction T with
  | nil => rfl
  | cons q T ih => simp [tCount, ih]

@[simp] theorem tCount_tLayer (T : List V) : tCount (tLayer T) = T.length := by
  simpa [tLayer] using tCount_map_T T

/-- **T-count of the construction.** The H-CZ-T-H gate list has exactly
`|T|` T gates. -/
theorem tCount_circuit (verts : List V) (E : List (V × V)) (T : List V) :
    tCount (circuit verts E T) = T.length := by
  simp [circuit, tCount_append]

/-- **Gate count of the construction.** The H-CZ-T-H gate list has
`2 |verts| + |E| + |T|` gates. -/
theorem gateCount_circuit (verts : List V) (E : List (V × V)) (T : List V) :
    (circuit verts E T).length = 2 * verts.length + E.length + T.length := by
  simp [circuit, hadamardLayer, czLayer, tLayer, List.length_append, List.length_map]
  omega

/-- Specialisation to the full vertex range `List.finRange n`; this is the
form used by the concrete `D_{m,g}` checks. -/
theorem sopEdges_finRange {n : ℕ} (E : List (Fin n × Fin n)) (T : List (Fin n))
    (hE : ∀ u v, (u, v) ∈ E → u ∈ List.finRange n ∧ v ∈ List.finRange n) :
    (run (circuit (List.finRange n) E T) initialState).edges = E :=
  sopEdges_circuit (verts := List.finRange n) (E := E) (T := T)
    (List.nodup_finRange n) hE

end CircuitSimulationCostFrontier
