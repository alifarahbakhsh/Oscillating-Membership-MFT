module Model {
    
    /**** State ****/

    datatype EventType = TriggerSleep | Sleep | Wakeup | Timeout

    class Event {
        var evType: EventType
        var time: nat
        // Do we even need event length?
        var length: nat
        // The agent in which the event happens.
        var location: nat
        // The class constructor
        constructor Init(initEvType: EventType, initTime: nat, initLength: nat, initLocation: nat) {
            evType := initEvType;
            time := initTime;
            length := initLength;
            location := initLocation;
        }
    }

    // The state abstraction in our model. Contains:
    //      1. time: the current timestep.
    //      2. workers: the state of the workers. 1 means active, 0 means idle.
    //      3. workersCMView: the CM's view of the workers' state. 1 means active, 0 means idle.
    //      4. pending: the Events scheduled for every timestep, implemented as a map from timestep to array of Events.
    datatype State = State(time: nat, workers: seq<nat>, workersCMView: seq<nat>, pending: map<nat, array<Event>>)

    /**** Functions of state and its fields ****/
    
    function numActive(workers: seq<nat>): int {
        // A function inductively counting the number of active workers in a given sequence of worker states.
        //      1. Inputs:
        //          a. workers: a sequence of worker states.
        if |workers| == 0 then 0
        else (if workers[0] == 1 then 1 else 0) + numActive(workers[1..])
    }

    function pickAvailableWorker(workers: seq<nat>): nat {
        // A function that picks the first (index order) worker that the CM deems idle.
        //      1. Inputs:
        //          a. workers: the workers' state as perceived by the CM.
        //      2. Output:
        //          a. An index corresponding to a worker.
        if |workers| == 0 then 0
        else if workers[0] == 0 then 0
        else 1 + pickAvailableWorker(workers[1..])
    }

    function remainingTriggerSleeps(s: State, idx: nat, lastTriggerEventTime: int): (res: nat)
    requires lastTriggerEventTime <= getHighestTimestep(s.pending.Keys)
    ensures (forall i :: s.time <= i <= getHighestTimestep(s.pending.Keys) ==> countTriggerSleeps(s.pending[idx][..]) == 0) ==> res == 0 
    {
        // This function inductively determines the number of remaining Events of type
        // TriggerSleep until a given timestep, for a given state. If the timestep is
        // before the time of the state, it returns 0. It starts counting from an idx
        // that captures the current timestep under scrutiny, moving inductively towards
        // the end.
        //      1. Inputs:
        //          a. s: a given state.
        //          b. idx: the current timestep under scrutiny during the induction towards
        //              lastTriggerEventTime.
        //          c. lastTriggerEventTime: the timestep until which we count the number of
        //              Events of type TriggerSleep remaining.
        //      2. Outputs:
        //          a. The number of Events of type TriggerSleep remaining, starting from
        //              timestep idx and ending at timestep lastTriggerEventTime.
        if lastTriggerEventTime < s.time then 0
        else if idx <= lastTriggerEventTime then countTriggerSleeps(s.pending[idx][..]) + remainingTriggerSleeps(s, idx + 1, lastTriggerEventTime)
        else 0
    }

    function countTriggerSleeps(evSeq: seq<Event>): nat {
        // This function inductively counts the number of Events of type TriggerSleep in
        // a given sequence of Events.
        //      1. Inputs:
        //          a. evSeq: a sequence of Events.
        //      2. Outputs:
        //          a. the number of Events of type TriggerSleep in evSeq.
        if |evSeq| == 0 then 0
        else (if evSeq[0].evType == TriggerSleep then 1 else 0) + countTriggerSleeps(evSeq[1..])
    }

    function lastTriggerSleepTime(s: State, timestep: int): (res: int)
    ensures res <= timestep
    {
        // This function inductively determines the last timestep at which a TriggerSleep Event is
        // scheduled in a given state. It starts searching from an input timestep, and
        // moves downwards. If this timestep is -1, it returns -1.
        //      1. Inputs:
        //          a. s: an input state.
        //          b. timeStep: some timestep.
        //      2. Outputs:
        //          a. the last timestep at which a TriggerSleep Event is scheduled in s.
        if timestep == -1 then -1
        else if timestep < s.time then -1
        else if !(timestep in s.pending.Keys) then lastTriggerSleepTime(s, timestep - 1)
        else if hasTriggerSleep(s.pending[timestep][..]) then timestep
        else lastTriggerSleepTime(s, timestep - 1)
    }

    function hasTriggerSleep(evSeq: seq<Event>): bool {
        // This function inductively determines whether a sequence of Events has an Event of type
        // TriggerSleep in it.
        //      1. Inputs:
        //          a. evSeq: a sequence of Events.
        //      2. Outputs:
        //          a. Whether the input sequence has an Event of type TriggerSleep.
        if |evSeq| == 0 then false
        else (if evSeq[0].evType == TriggerSleep then true else hasTriggerSleep(evSeq[1..]))
    }

    function getHighestTimestep(timesteps: set<nat>): int {
        // This function receives a set of timesteps of type 'nat', and returns the
        // largest one if the set is nonempty, and -1 otherwise.
        //      1. Inputs:
        //          a. timesteps: a set of timesteps.
        //      2. Outputs:
        //          a. The largest timestep if present, and -1 otherwise.
        var v :| v in timesteps;
        if timesteps == {} then -1
        else if timesteps == {v} then v
        else Max(v, getHighestTimestep(timesteps - {v}))
    }

    function Max(x: nat, y: nat): nat {
        // This function receives two natural numbers, and returns their maximum.
        //      1. Inputs:
        //          a. x: a natural number.
        //          b. y: a natural number.
        //      2. Outputs:
        //          a. The maximum of the inputs.
        if x < y then y else x
    }

    function timeUntilNextTriggerSleep(s: State, idx: nat): (res: int)
    // If this function returns -1, it means that there are no TriggerSleep Events
    // left, which means remainingTriggerSleeps has to be 0. I might need to encode
    // this as a postcondition.
    requires s.time <= idx
    ensures res < 0 ==> forall i :: s.time <= i <= getHighestTimestep(s.pending.Keys) ==> !(hasTriggerSleep(s.pending[i][..]))
    {
        if idx > getHighestTimestep(s.pending.Keys) then -1
        else if hasTriggerSleep(s.pending[idx][..]) then idx - s.time
        else timeUntilNextTriggerSleep(s, idx + 1)
    }

    function hasParticularTimeoutEvent(evSeq: seq<Event>, worker: nat): bool {
        if |evSeq| == 0 then false
        else if (evSeq[0].evType == Timeout) && (evSeq[0].location == worker) then true else hasParticularTimeoutEvent(evSeq[1..], worker)
    }
    
    function timeUntilNextWakeup(s: State): int {
        0
    }

    function numPendingSleeps(s: State): int {
        0
    }

    /**** Predicates ****/

    predicate WorkersTypeCheck(workers: seq<nat>) {
        forall i :: 0 <= i < |workers| ==> workers[i] in {0, 1}
    }

    predicate PendingEventsTypeCheck(pending: map<nat, array<Event>>) {
        // TODO: Fill this up!
        true
    }

    predicate EventIsValid(s: State, ev: Event) {
        0 <= ev.location < |s.workers|
    }
    
    predicate StateTypeChecks(s: State) {
        && WorkersTypeCheck(s.workers)
        && WorkersTypeCheck(s.workersCMView)
        && PendingEventsTypeCheck(s.pending)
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

    predicate TimersAreValid(timeoutCM: nat, tSleep: nat, tWakeup: nat) {
        && timeoutCM > 0 && tSleep > 0 && tWakeup > 0
    }

    predicate IsRecovering(s: State, minWorkers: nat) {
        // A predicate checking whether the state is one in which the system is trying
        // to recover, and has not yet reached the good states.
        //      1. Inputs:
        //          a. s: the current state.
        //          b. minWorkers: the minimum number of workers required by the CM.
        numActive(s.workers) < minWorkers
    }
    
    predicate SleepsDecrease(s: State, s': State) {
        (numPendingSleeps(s) == 0 ==> numPendingSleeps(s') == 0) && (numPendingSleeps(s) > 0 ==> numPendingSleeps(s') <= numPendingSleeps(s))
    }

    predicate NextWakeupCloser(s: State, s': State) {
        timeUntilNextWakeup(s') < timeUntilNextWakeup(s)
    }

    predicate IsStabilizingScheduler(timeoutCM: nat, tSleep: nat, tWakeup: nat) {
        tWakeup + timeoutCM < tSleep
    }

    predicate LastTriggerSleepTimeDoesntChange(s: State, s': State, timeoutCM: nat, tSleep: nat, tWakeup: nat) {
        lastTriggerSleepTime(s', getHighestTimestep(s'.pending.Keys)) == lastTriggerSleepTime(s, getHighestTimestep(s.pending.Keys))
    }

    predicate HighestTimestepIncreases(s: State, s': State) {
        getHighestTimestep(s.pending.Keys) <= getHighestTimestep(s'.pending.Keys) 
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
    {
        var whichWorker := ev.location;
        var newWorkersArr := new nat[|s.workers|];
        forall i | 0 <= i < |s.workers| {
            newWorkersArr[i] := (if i == ev.location then 0 else s.workers[i]);
        }
        s' := State(s.time, newWorkersArr[..], s.workersCMView, s.pending);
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
        var whichWorker := ev.location;
        var newWorkersArr := new nat[|s.workers|];
        forall i | 0 <= i < |s.workers| {
            newWorkersArr[i] := (if i == ev.location then 1 else s.workers[i]);
        }
        var newEv: Event := new Event.Init(Timeout, s.time + timeoutCM, 0, whichWorker);
        var newPending := AddToPending(s.pending, newEv);
        s' := State(s.time, newWorkersArr[..], s.workersCMView, newPending);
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
            s' := State(s.time, s.workers, newWorkersCMView, newPending2);
        }
    }

    /**** An execution step ****/

    /* I have decided to express the step imperatively and not declaratively. 
     This is because I want to map our liveness proof to proving that a while
     loop terminates, where the guard of the while loop is reaching the good
     states. */

    method Step(s: State, timeoutCM: nat, tSleep: nat, tWakeup: nat) returns (s': State)
    // This method implements a single execution step, where all agents take the step
    // together. It basically is an Event handler: at each timestep, it handles all
    // Events scheduled for that step. The Events are stored within the state. It also
    // increments the timestep after it is done with the Events.
    //      1. Input: current state.
    //      2. Output: next state.
    requires TimersAreValid(timeoutCM, tSleep, tWakeup)
    ensures LastTriggerSleepTimeDoesntChange(s, s', timeoutCM, tSleep, tWakeup)
    ensures HighestTimestepIncreases(s, s')
    {
        var i: int := 0;
        var tmpState := s;
        var now := s.time;
        while i < s.pending[now].Length
        invariant 0 <= i <= s.pending[now].Length
        {
            var ev := s.pending[now][i];
            assert now == ev.time;
            match ev.evType {
                case Sleep => tmpState := HandleSleep(tmpState, ev);
                case Wakeup => tmpState := HandleWakeup(tmpState, ev, timeoutCM);
                case Timeout => tmpState := HandleTimeout(tmpState, ev, tSleep, tWakeup);
                case TriggerSleep => tmpState := HandleSleep(tmpState, ev);
            }
            i := i + 1;
        }
        s' := State(now + 1, tmpState.workers, tmpState.workersCMView, tmpState.pending);
    }
}