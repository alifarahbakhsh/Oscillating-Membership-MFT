module Model2 {
    // At points I have also used 0, 1, and 2 to refer to TriggerSleep, Sleep, and Wakeup, respectively.
    datatype Event = TriggerSleep(time: nat, location: nat) | Sleep(time: nat, location: nat) | Wakeup(time: nat, location: nat) | Timeout(time: nat, location: nat)

    datatype State = State(time: nat, evCursor: nat, workers: seq<nat>, workersCMView: seq<nat>, pending: map<nat, array<Event>>, numActive: nat, numTriggerSleep: nat, dunts: int, duns: int, dunw: int)

    predicate TriggerSleepAction(s: State, s': State, ev: Event)
    {
        // Update time and event cursor.
        && s.evCursor == s.pending[s.time].Length - 1 ==> (s'.time == s.time + 1 && s'.evCursor == 0)
        && s.evCursor < s.pending[s.time].Length - 1 ==> (s'.time == s.time && s'.evCursor == s.evCursor + 1)
        // Update workers.
        && true
        // Update workersCMView.
        && s'.workersCMView == s.workersCMView
        // Update pending.
        && s'.pending == s.pending
        // Update numActive and numTriggerSleep
        && true
        && s'.numTriggerSleep == s.numTriggerSleep - 1
        // Update tunts, tunw, and tuns.
        && true
        && true
        && true
    }

    predicate SleepAction(s: State, s': State, ev: Event) {
        true
    }

    predicate WakeupAction(s: State, s': State, ev: Event) {
        true
    }

    predicate TimeoutAction(s: State, s': State, ev: Event) {
        true
    }


    predicate NextStep(s: State, s': State, ev: Event, timeoutCM: nat, tSleep: nat, twakeup: nat) {
        match ev {
            case TriggerSleep => TriggerSleepAction(s, s', ev)
            case Sleep => SleepAction(s, s', ev)
            case Wakeup => WakeupAction(s, s', ev)
            case Timeout => TimeoutAction(s, s', ev)
        }
    }

    predicate Next(s: State, s': State, timeoutCM: nat, tSleep: nat, tWakeup: nat) {
        NextStep(s, s', s.pending[s.time][s.evCursor], timeoutCM, tSleep, tWakeup)
    }

    /**** Useful predicates ****/

    predicate EventIsValid(s: State, ev: Event) {
        0 <= ev.location < |s.workers|
    }

    predicate StateIsValid(s: State) {
        && s.evCursor <= s.pending[s.time].Length - 1
        && |s.workers| == |s.workersCMView|
        && true
    }

    predicate IsValidInitialConfig(initState: State, minWorkers: nat, timeoutCM: nat) {
        && 0 < minWorkers
        && 0 < |initState.workers|
        && 0 < |initState.workersCMView|
        && |initState.workers| == |initState.workersCMView|
        && minWorkers < |initState.workers|
        && numActive(initState.workersCMView) == minWorkers
        // For every worker that the CM deems active, there is a Timeout Event appropriately scheduled.
        && forall i :: ((0 <= i < |initState.workersCMView|) && (initState.workersCMView[i] == 1)) ==> (exists t: nat :: (initState.time <= t <= initState.time + timeoutCM) && (hasParticularTimeoutEvent(initState.pending[t][..], i)))
        // For every timestep present in the initial pending Events, there exists at least one pending Event. 
        && forall i :: i in initState.pending.Keys ==> initState.pending[i].Length != 0
    }

    /**** Useful functions ****/

    function updateNumActive(s: State, ev: Event): nat
    {
        match ev {
            case TriggerSleep => (if s.workers[ev.location] == 1 then s.numActive - 1 else s.numActive)
            case Sleep => (if s.workers[ev.location] == 1 then s.numActive - 1 else s.numActive)
            case Wakeup => (if s.workers[ev.location] == 0 then s.numActive + 1 else s.numActive)
            case Timeout => s.numActive
        }
    }

    function updateDunts(s: State): int
    requires s.numTriggerSleep >= 1 && s.dunts >= 0
    {
        if s.numTriggerSleep == 1 then -1
        else (if hasTriggerSleep(s, s.evCursor + 1, s.time) then ) s.dunts - 1
    }

    function updateTuns(s: State): int
    {
        if s.tuns == -1 then -1
        else (if hasSleepDuring(s, s.evCursor + 1, s.time) then s.tuns else s.tunts - 1)
    }

    function updateIrrelevantDU(s: State, d: int): int
    requires d != -1 ==> d > 0
    {
        if d == -1 then -1 else d - 1
    }

    function hasTriggerSleepDuring(s: State, cursor: nat, time: nat): bool
    requires time in s.pending.Keys
    {
        if cursor >= s.pending[time].Length then false
        else if s.pending[time][cursor] is TriggerSleep then true
        else hasTriggerSleepDuring(s, cursor + 1, time)
    }

    /**** Event handlers and auxiliary methods ****/

    method AddToPending(pending: map<nat, array<Event>>, ev: Event) returns (newPending: map<nat, array<Event>>)
    // An auxiliary method that adds an Event to a map of pending Events.
    //      1. Inputs:
    //          a. pending: current map of pending Events.
    //          b. ev: the Event to be added.
    //      2. Outputs:
    //          a. newPending: the resulting map of Events.
    {
        if ev.time in pending {
            var numEvents := pending[ev.time].Length;
            var newArray: array<Event> := new Event[numEvents + 1];
            forall i | 0 <= i < numEvents {
                newArray[i] := pending[ev.time][i];
            }
            newArray[numEvents] := ev;
            newPending := pending[ev.time := newArray];
        } else {
            var newArray: array<Event> := new Event[1];
            newArray[0] := ev;
            newPending := pending[ev.time := newArray];
        }
    }

    method GetNewCMView(view: seq<nat>, sleepWorker: nat, wakeupWorker: nat) returns (newView: seq<nat>)
    // This method takes in the current CM view and a pair of sleep and wakeup Events,
    // and returns an updated CM view where the sleeping worker is now deemed idle, and
    // the awakening worker active.
    //      1. Inputs:
    //          a. view: the current CM view.
    //          b. sleepWorker: the sleeping worker.
    //          c. wakeupWorker: the awakening worker.
    //      2. Outputs:
    //          a. newView: the resulting CM view.
    {
        var newViewArray := new nat[|view|];
        forall i | 0 <= i < |view| {
            newViewArray[i] := (if i == sleepWorker then 0 else if i == wakeupWorker then 1 else view[i]);
        }
        newView := newViewArray[..];
    }
    
    method HandleTriggerSleep(s: State, ev: Event) returns (s': State)
    // This method handles a TriggerSleep Event by updating the state of the corresonding
    // worker.
    //      1. Inputs:
    //          a. s: the current state.
    //          b. ev: the TriggerSleep Event.
    //      2. Outputs:
    //          a. s': the resulting state.
    requires ev.evType == TriggerSleep
    requires EventIsValid(s, ev)
    requires StateIsValid(s)
    {
        var newWorkersArr := new nat[|s.workers|];
        forall i | 0 <= i < |s.workers| {
            newWorkersArr[i] := (if i == ev.location then 0 else s.workers[i]);
        }
        var newNumActive := updateNumActive(s, ev);
        var newNumTriggerSleep := s.numTriggerSleep - 1;
        var newDunts := updateDunts(s);
        var newTuns := updateIrrelevantTU(s, 1);
        var newTunw := updateIrrelevantTU(s, 2);
        s' := State(s.time, s.evCursor, newWorkersArr[..], s.workersCMView, s.pending, newNumActive, newNumTriggerSleep, newDunts, s.Duns - 1, newTunw);
    }
    
    method HandleSleep(s: State, ev: Event) returns (s': State)
    // This method handles a sleep Event by updating the state of the corresonding
    // worker.
    //      1. Inputs:
    //          a. s: the current state.
    //          b. ev: the sleep Event.
    //      2. Outputs:
    //          a. s': the resulting state.
    requires ev.evType == Sleep
    requires EventIsValid(s, ev)
    requires StateIsValid(s)
    {
        var newTime, newEvCursor := updateTimeNCursor(s);
        var newWorkersArr := new nat[|s.workers|];
        forall i | 0 <= i < |s.workers| {
            newWorkersArr[i] := (if i == ev.location then 0 else s.workers[i]);
        }
        var newNumActive := updateNumActive(s, ev);
        var newTunts := updateIrrelevantTU(s, 0);
        var newTuns := updateTuns(s);
        var newTunw := updateIrrelevantTU(s, 2);
        s' := State(newTime, newEvCursor, newWorkersArr[..], s.workersCMView, s.pending, newNumActive, s.numTriggerSleep, newTunts, newTuns, newTunw);
    }

    method HandleWakeup(s: State, ev: Event, timeoutCM: nat) returns (s': State)
    // This method handles a wakeup Event by: (i) updating the state of the corresponding
    // worker, and (ii) scheduling a tentative timeout Event at the CM, corresponding to
    // the awakening worker.
    //      1. Inputs:
    //          a. s: the current state.
    //          b. ev: the wakeup Event.
    //          c. timeoutCM: the time it takes for the CM to timeout.
    //      2. Outputs:
    //          a. s': the resulting state.
    requires ev.evType == Wakeup
    requires EventIsValid(s, ev)
    requires timeoutCM > 0
    {
        var newTime, newEvCursor := updateTimeNCursor(s);
        var newWorkersArr := new nat[|s.workers|];
        forall i | 0 <= i < |s.workers| {
            newWorkersArr[i] := (if i == ev.location then 1 else s.workers[i]);
        }
        var newEv: Event := new Event.Init(Timeout, s.time + timeoutCM, 0, whichWorker);
        var newPending := AddToPending(s.pending, newEv);
        s' := State(s.time, newWorkersArr[..], s.workersCMView, newPending, );
    }

    method HandleTimeout(s: State, ev: Event, tSleep: nat, tWakeup: nat) returns (s': State)
    // This method handles a timeout Event, where the Event's location signifies the worker
    // that is timing out. The handler (i) picks an available idle worker, (ii) schedules
    // a pair of sleep and wakeup Events corresponding to the sleeping worker and the picked
    // idle worker, and (iii) updates the CM's view of the workers' state. The handler ignores
    // the timeout Event if the CM already deems the associated worker to be idle.
    //      1. Inputs:
    //          a. s: the current state.
    //          b. ev: the timeout Event.
    //          c. tSleep: the sleep delay.
    //          d. tWakeup: the wakeup delay.
    //      2. Outputs:
    //          a. s': the resulting state.
    requires ev.evType == Timeout
    requires EventIsValid(s, ev)
    requires tSleep > 0 && tWakeup > 0
    {
        if s.workersCMView[ev.location] == 0 {
            s' := s;
        }
        else {
            var sleepWorker := ev.location;
            var wakeupWorker := pickAvailableWorker(s.workersCMView);
            var sleepEvent := new Event.Init(Sleep, s.time + tSleep, 0, sleepWorker);
            var wakeupEvent := new Event.Init(Wakeup, s.time + tWakeup, 0, wakeupWorker);
            var newPending1 := AddToPending(s.pending, sleepEvent);
            var newPending2 := AddToPending(newPending1, wakeupEvent);
            var newWorkersCMView := GetNewCMView(s.workersCMView, sleepWorker, wakeupWorker);
            s' := State(s.time, s.workers, newWorkersCMView, newPending2, );
        }
    }
    
    method Tick(s: State) returns (s': State)
    {
        if s.evCursor == s.pending[s.time].Length - 1 {
            s' := State(s.time + 1, 0, s.workers, s.workersCMView, s.pending, s.numActive, s.numTriggerSleep, s.dunts, s.duns, s.dunw);
        } else {
            s' := State(s.time, s.evCursor + 1, s.workers, s.workersCMView, s.pending, s.numActive, s.numTriggerSleep, s.dunts, s.duns, s.dunw);
        }
    }
    
    method TakeStep(s: State, timeoutCM: nat, tSleep: nat, twakeup: nat) returns (s': State)
    {
        var ev := s.pending[s.time][s.evCursor];
        var tmpState := s;
        match ev {
            case TriggerSleep => tmpState := HandleSleep(s, ev);
            case Sleep => tmpState := HandleSleep(s, ev);
            case Wakeup => tmpState := HandleWakeup(s, ev, timeoutCM);
            case Timeout => tmpState := HandleTimeout(s, ev, tSleep, tWakeup);
        }
        s' := Tick(tmpState);
    }
}